import RoundRefine

/-! A delayed displacement of any schedule, seen on a fine uniform grid. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

/-- Grid times `q` that round the times `s` up. -/
structure Fits (s : ℕ → ℝ) (J n : ℕ) (q : ℕ → ℕ) : Prop where
  zero : q 0 = 0
  last : q J = n
  mono : ∀ i j, i ≤ j → j ≤ J → q i ≤ q j
  up : ∀ i j, i ≤ j → j ≤ J → s i ≤ s j
  near : ∀ j < J, |((q (j + 1) : ℝ) - q j) / n - (s (j + 1) - s j)| ≤ 1 / n
  pos : ∀ j < J, q (j + 1) = q j → s (j + 1) - s j = 0
  late : ∀ j ≤ J, (q j : ℝ) ≤ n * s j + 1

/-- Rescaling of the increment over a rounded interval. -/
def fix (s : ℕ → ℝ) (n : ℕ) (q : ℕ → ℕ) (j : ℕ) : ℝ :=
  √(n * (s (j + 1) - s j) / ((q (j + 1) : ℝ) - q j))

/-- The coarse problem as a function of the fine one. -/
def shrink (s : ℕ → ℝ) (J n : ℕ) (q : ℕ → ℕ) (p : Access.Input 1 n) : Access.Input 1 J :=
  (p.1, fun j _ => fix s n q j * ((seeded n).pos (q (j + 1)) p - (seeded n).pos (q j) p))

variable {s : ℕ → ℝ} {J n : ℕ} {q : ℕ → ℕ}

/-- Indicator of the interval from `a` to `b`. -/
def ind (a b i : ℕ) : ℝ := (if i < b then 1 else 0) - (if i < a then 1 else 0)

lemma ind_eq {a b : ℕ} (hab : a ≤ b) (i : ℕ) : ind a b i = if i ∈ Finset.Ico a b then 1 else 0 := by
  unfold ind
  by_cases h1 : i < a
  · rw [if_pos h1, if_pos (by omega), if_neg (by rw [Finset.mem_Ico]; omega), sub_self]
  · by_cases h2 : i < b
    · rw [if_neg h1, if_pos h2, if_pos (by rw [Finset.mem_Ico]; omega), sub_zero]
    · rw [if_neg h1, if_neg h2, if_neg (by rw [Finset.mem_Ico]; omega), sub_self]

lemma ind_sum {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : ∑ i : Fin n, ind a b i = (b : ℝ) - a := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ind a b i) n]
  simp_rw [ind_eq hab]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 fun i hi =>
    Finset.mem_range.2 ((Finset.mem_Ico.1 hi).2.trans_le hb), Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, mul_one, Nat.cast_sub hab]

lemma block {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) (p : Access.Input 1 n) :
    (seeded n).pos b p - (seeded n).pos a p = ∑ i : Fin n, ind a b i * nums n p i := by
  rw [seeded_pos hb, seeded_pos (hab.trans hb), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold ind nums; ring

/-- A multiple of a block has a small first moment when its variance is small. -/
lemma block_abs {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) (c : ℝ) :
    MemLp (fun p => c * ((seeded n).pos b p - (seeded n).pos a p)) 2 (Access.inputs n (even n)) ∧
      ∫ p, |c * ((seeded n).pos b p - (seeded n).pos a p)| ∂(Access.inputs n (even n)) ≤
        √(c ^ 2 * (((b : ℝ) - a) / n)) := by
  obtain ⟨l, -, k⟩ := abs_comb (fun i : Fin n => mesh n i) fun i => c * ind a b i
  have e : ∀ p, c * ((seeded n).pos b p - (seeded n).pos a p) =
      ∑ i : Fin n, c * ind a b i * nums n p i := fun p => by
    rw [block hab hb, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  refine ⟨l.comp_measurePreserving (nums_law n), ?_⟩
  have m : Measurable fun x : Fin n → ℝ => |∑ i : Fin n, c * ind a b i * x i| := by fun_prop
  have t := integral_map (nums_law n).measurable.aemeasurable (μ := Access.inputs n (even n))
    m.aestronglyMeasurable
  rw [(nums_law n).map_eq] at t
  rw [← t]
  refine k.trans (le_of_eq ?_)
  congr 1
  have sq : ∀ i : Fin n, (c * ind a b i) ^ 2 * (mesh n i : ℝ) = c ^ 2 / n * ind a b i := fun i => by
    rw [mesh_coe, ind_eq hab]; split_ifs <;> ring
  simp_rw [sq]
  rw [← Finset.mul_sum, ind_sum hab hb]; ring

variable (F : Fits s J n q)
include F

lemma Fits.le {j : ℕ} (hj : j ≤ J) : q j ≤ n := F.last ▸ F.mono j J hj le_rfl

lemma Fits.gap {j : ℕ} (hj : j < J) : 0 ≤ s (j + 1) - s j := sub_nonneg.2 (F.up _ _ j.le_succ hj)

/-- The rescaling is close to one. -/
lemma Fits.fix_near (hn : 0 < n) {j : ℕ} (hj : j < J) :
    fix s n q j ^ 2 * (((q (j + 1) : ℝ) - q j) / n) = s (j + 1) - s j ∧
      (1 - fix s n q j) ^ 2 * (((q (j + 1) : ℝ) - q j) / n) ≤ 1 / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have g := F.gap hj
  have m := F.mono j (j + 1) j.le_succ hj
  rcases m.eq_or_lt with h | h
  · have z := F.pos j hj h.symm
    rw [← h, sub_self, zero_div, mul_zero, mul_zero, z]
    exact ⟨rfl, by positivity⟩
  have N0 : (0 : ℝ) < (q (j + 1) : ℝ) - q j := sub_pos.2 (by exact_mod_cast h)
  have near := F.near j hj
  set N := (q (j + 1) : ℝ) - q j
  set g' := s (j + 1) - s j
  have a0 : 0 < N / n := by positivity
  have c2 : fix s n q j ^ 2 * (N / n) = g' := by
    have : fix s n q j ^ 2 = n * g' / N := Real.sq_sqrt (by positivity)
    rw [this]; field_simp
  refine ⟨c2, ?_⟩
  have c0 : 0 ≤ fix s n q j := Real.sqrt_nonneg _
  set c := fix s n q j
  refine le_trans ?_ near
  have e : N / n - g' = (1 - c) * (1 + c) * (N / n) := by rw [← c2]; ring
  rw [e, abs_mul, abs_mul, abs_of_pos a0, abs_of_nonneg (by linarith : 0 ≤ 1 + c), ← sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ a0.le
  rw [pow_two]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The coarse problem has the right law.** -/
theorem shrink_law (hn : 0 < n) {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ} (hS : Access.Schedule J S)
    (e : ∀ j, S j 0 0 = s j) :
    MeasurePreserving (shrink s J n q) (Access.inputs n (even n)) (Access.inputs J S) := by
  classical
  have lin := linear_law (κ := Fin J) (fun i : Fin n => mesh n i)
    (fun j => ((S (j + 1) - S j) 0 0).toNNReal)
    (fun j i => fix s n q j * ind (q j) (q (j + 1)) i) (by
    intro j l
    have mj := F.mono j (j + 1) (Nat.le_succ _) j.2
    have ml := F.mono l (l + 1) (Nat.le_succ _) l.2
    split_ifs with h
    · subst h
      have a : ∀ i : Fin n, fix s n q j * ind (q j) (q (j + 1)) i *
          (fix s n q j * ind (q j) (q (j + 1)) i) * (mesh n i : ℝ) =
            fix s n q j ^ 2 / n * ind (q j) (q (j + 1)) i := fun i => by
        rw [mesh_coe, ind_eq mj]; split_ifs <;> ring
      simp_rw [a]
      rw [← Finset.mul_sum, ind_sum mj (F.le j.2), Real.coe_toNNReal _ (hS.mono j j.2).diag_nonneg,
        Matrix.sub_apply, e, e, ← (F.fix_near hn j.2).1]
      ring
    · refine Finset.sum_eq_zero fun i _ => ?_
      have z : ind (q j) (q (j + 1)) i * ind (q l) (q (l + 1)) i = 0 := by
        rw [ind_eq mj, ind_eq ml]
        by_cases h1 : i.1 ∈ Finset.Ico (q j) (q (j + 1))
        · by_cases h2 : i.1 ∈ Finset.Ico (q l) (q (l + 1))
          · exfalso
            rw [Finset.mem_Ico] at h1 h2
            rcases lt_or_gt_of_ne (fun c : j.1 = l.1 => h (Fin.ext c)) with c | c
            · have := F.mono (j + 1) l c l.2.le; omega
            · have := F.mono (l + 1) j c j.2.le; omega
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      calc _ = fix s n q j * fix s n q l * (ind (q j) (q (j + 1)) i * ind (q l) (q (l + 1)) i) *
            (mesh n i : ℝ) := by ring
        _ = 0 := by rw [z, mul_zero, zero_mul])
  have p1 := measurePreserving_pi (fun j : Fin n => Access.gauss (even n (j + 1) - even n j))
    (fun j : Fin n => gau (mesh n j)) fun j => even_law n j
  have p2 := measurePreserving_pi (fun j : Fin J => gau ((S (j + 1) - S j) 0 0).toNNReal)
    (fun j : Fin J => Access.gauss (S (j + 1) - S j)) fun j => gauss_lift (hS.mono j j.2)
  have all := (MeasurePreserving.id (volume : Measure unitInterval)).prod (p2.comp (lin.comp p1))
  have eq : shrink s J n q = Prod.map id ((fun (a : Fin J → ℝ) i => (fun (x : ℝ) (_ : Fin 1) => x) (a i)) ∘
      (fun (x : Fin n → ℝ) (j : Fin J) => ∑ i : Fin n, fix s n q j * ind (q j) (q (j + 1)) i * x i) ∘
        fun (a : Fin n → Fin 1 → ℝ) i => a i 0) := by
    funext p
    refine Prod.ext rfl (funext fun j => funext fun _ => ?_)
    simp only [shrink]
    rw [block (F.mono j (j + 1) (Nat.le_succ _) j.2) (F.le j.2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [nums]; ring
  rw [eq]
  exact all

/-- Information about the first coarse increments is known on the fine grid in time. -/
lemma shrink_info {j : ℕ} (hj : j ≤ J) :
    (Access.before 1 J j).comap (shrink s J n q) ≤ Access.before 1 n (q j) := by
  unfold Access.before
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have m : Measurable[Access.before 1 n (q j)] fun p : Access.Input 1 n =>
      fun i : {i : Fin J // i.1 < j} => (shrink s J n q p).2 i := by
    refine @measurable_pi_lambda _ _ _ (Access.before 1 n (q j)) _ _ fun i => ?_
    refine @measurable_pi_lambda _ _ _ (Access.before 1 n (q j)) _ _ fun _ => ?_
    have i2 := i.2
    have a1 := (Walk.pos_meas (W := seeded n) (F.le (by omega : i.1.1 + 1 ≤ J))).mono
      ((seeded n).mono (F.mono (i.1.1 + 1) j i2 hj)) le_rfl
    have a2 := (Walk.pos_meas (W := seeded n) (F.le (by omega : i.1.1 ≤ J))).mono
      ((seeded n).mono (F.mono i.1.1 j i2.le hj)) le_rfl
    exact (a1.sub a2).const_mul _
  exact (seed_meas n (q j)).prodMk m

/-- The coarse walk ends near the fine one. -/
lemma shrink_near (hn : 0 < n) : Integrable (fun p => (seeded n).pos n p -
      ∑ j, (shrink s J n q p).2 j 0) (Access.inputs n (even n)) ∧
    ∫ p, |(seeded n).pos n p - ∑ j, (shrink s J n q p).2 j 0| ∂(Access.inputs n (even n)) ≤
      J * √(1 / n) := by
  have e : ∀ p, (seeded n).pos n p - ∑ j, (shrink s J n q p).2 j 0 = ∑ j ∈ Finset.range J,
      (1 - fix s n q j) * ((seeded n).pos (q (j + 1)) p - (seeded n).pos (q j) p) := fun p => by
    have t := Finset.sum_range_sub (fun j => (seeded n).pos (q j) p) J
    rw [F.zero, F.last, show (seeded n).pos 0 p = 0 by simp [Walk.pos], sub_zero] at t
    simp only [shrink]
    rw [Fin.sum_univ_eq_sum_range (fun j => fix s n q j *
      ((seeded n).pos (q (j + 1)) p - (seeded n).pos (q j) p)) J, ← t, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have b : ∀ j ∈ Finset.range J, _ := fun j hj =>
    block_abs (F.mono j (j + 1) j.le_succ (Finset.mem_range.1 hj)) (F.le (Finset.mem_range.1 hj))
      (1 - fix s n q j)
  have i : ∀ j ∈ Finset.range J, Integrable (fun p => (1 - fix s n q j) *
      ((seeded n).pos (q (j + 1)) p - (seeded n).pos (q j) p)) (Access.inputs n (even n)) :=
    fun j hj => (b j hj).1.integrable (by norm_num)
  simp_rw [e]
  refine ⟨integrable_finsetSum _ i, ?_⟩
  calc _ ≤ ∫ p, ∑ j ∈ Finset.range J, |(1 - fix s n q j) *
        ((seeded n).pos (q (j + 1)) p - (seeded n).pos (q j) p)| ∂(Access.inputs n (even n)) :=
        integral_mono (integrable_finsetSum _ i).abs (integrable_finsetSum _ fun j hj => (i j hj).abs)
          fun p => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range J, ∫ p, |(1 - fix s n q j) *
        ((seeded n).pos (q (j + 1)) p - (seeded n).pos (q j) p)| ∂(Access.inputs n (even n)) :=
        integral_finsetSum _ fun j hj => (i j hj).abs
    _ ≤ ∑ _j ∈ Finset.range J, √(1 / (n : ℝ)) := Finset.sum_le_sum fun j hj =>
        (b j hj).2.trans (Real.sqrt_le_sqrt (F.fix_near hn (Finset.mem_range.1 hj)).2)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end GaussianRounds
