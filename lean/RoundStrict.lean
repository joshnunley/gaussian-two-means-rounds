import RoundApart

/-! The separation of the two starting points `z` and `-z`, uniform over grids with slopes that are
increasing and bounded before the last eighth of the time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

/-- Slopes on a grid of `8 * r` steps. -/
structure Slow (r : ℕ) (l : ℕ → ℝ) (L B : ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ l k
  mono : ∀ i j, i ≤ j → j < 8 * r → l i ≤ l j
  le : ∀ i < 7 * r, l i ≤ L
  sum : ∑ i ∈ Finset.range (8 * r), l i * (mesh (8 * r) i : ℝ) ≤ B

lemma mesh_sum {N a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (mesh N i : ℝ) = ((b : ℝ) - a) / N := by
  simp only [mesh_coe]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]; ring

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {r : ℕ} {L B : ℝ}

lemma Slow.fine (h : Slow r l L B) (hr : 0 < r) (hL : 0 ≤ L) {k : ℕ} (hk : k < 6 * r) :
    ∃ s c, Fine (full l (mesh (8 * r)) (8 * r) k) s c ∧ ∀ y, c y ≤ L + 1 / √(1 / 8) := by
  have hd := mesh_ne (N := 8 * r) (by omega)
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ : ∃ j, 8 * r - k = r + (j + 1) := ⟨8 * r - k - r - 1, by omega⟩
  have base := run_fine (c := fun _ => 0) h.nonneg hd nice_abs (k + r) j
  have e : full l (mesh (8 * r)) (8 * r) k =
      run l (mesh (8 * r)) (run l (mesh (8 * r)) (fun y => |y|) (k + r) (j + 1)) k r := by
    unfold full; rw [hj, run_add]
  rw [e]
  refine ⟨_, _, run_fine' h.nonneg hd base k r, fun y => ?_⟩
  refine bend_le h.nonneg hd base hL (fun i _ hi => h.le i (by omega)) (by norm_num) ?_ y
  rw [mesh_sum (by omega)]; push_cast; field_simp; ring

/-- Weights toward the positive side are log-convex up to a fixed square in the first half. -/
lemma Slow.semi (h : Slow r l L B) (hr : 0 < r) (hL : 0 ≤ L) {k : ℕ} (hk : k < 4 * r) :
    Semi (4 + (L + 1 / √(1 / 8)) * L) (lean l (mesh (8 * r)) (8 * r) k) := by
  have hd := mesh_ne (N := 8 * r) (by omega)
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  set Q := L + 1 / √(1 / 8) with hQd
  have Q0 : 0 ≤ Q := by positivity
  have hQ : ∀ k < 6 * r, ∃ s c, Fine (full l (mesh (8 * r)) (8 * r) k) s c ∧ ∀ y, c y ≤ Q :=
    fun k hk => h.fine hr hL hk
  have hm : ∀ i j, i ≤ j → j < 6 * r → l i ≤ l j := fun i j hij hj => h.mono i j hij (by omega)
  have a := lean_next h.nonneg hd hQ hm (by omega) (by omega : k + 1 < 6 * r)
    (lean_semi h.nonneg hd hQ hm (by omega) (6 * r - k - 2) (k + 1) (by omega))
  refine a.weaken (lean_nonneg h.nonneg hd k) ?_
  have s : 1 / 4 ≤ ∑ i ∈ Finset.Ico (k + 1) (6 * r), (mesh (8 * r) i : ℝ) := by
    rw [mesh_sum (by omega), div_le_div_iff₀ (by norm_num) (by push_cast; positivity)]
    have : (k : ℝ) + 1 ≤ 4 * r := by exact_mod_cast hk
    push_cast; linarith
  have s1 : 1 / (∑ i ∈ Finset.Ico (k + 1) (6 * r), (mesh (8 * r) i : ℝ)) ≤ 4 := by
    refine (one_div_le_one_div_of_le (by norm_num) s).trans (by norm_num)
  have l1 := h.le (6 * r - 1) (by omega)
  have l2 := h.nonneg k
  have : Q * (l (6 * r - 1) - l k) ≤ Q * L := mul_le_mul_of_nonneg_left (by linarith) Q0
  linarith

/-- Among consecutive points one gap is not small. -/
lemma one_gap {q : ℝ → ℝ} {e : ℝ} {P : ℕ} (hP : 0 < P) (h : q 1 + 1 ≤ q (1 + P * (e / 2))) :
    ∃ i < P, 1 / (P : ℝ) ≤ q (1 + (i + 1 : ℕ) * (e / 2)) - q (1 + i * (e / 2)) := by
  by_contra hn
  push Not at hn
  have P0 : (0 : ℝ) < P := by exact_mod_cast hP
  have a := Finset.sum_lt_sum_of_nonempty (s := Finset.range P) ⟨0, by simpa using hP⟩
    fun i hi => hn i (Finset.mem_range.1 hi)
  rw [Finset.sum_range_sub (fun i : ℕ => q (1 + i * (e / 2)))] at a
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  rw [mul_one_div, div_self P0.ne'] at a
  simp only [Nat.cast_zero, zero_mul, add_zero] at a
  linarith

lemma gap_grow (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (k n : ℕ) (η : ℝ) :
    Grow fun y => (mean l d k (n + 1) (y + η) - mean l d k (n + 1) y) * hit l d k (n + 1) y := by
  obtain ⟨m, C, C0, h⟩ := mean_grow hl hd k n
  refine ⟨((m.comp (measurable_id.add_const η)).sub m).mul (hit_grow hl hd _ _).1,
    C * (1 + |η|) + C, by positivity, fun y => ?_⟩
  obtain ⟨a1, a2⟩ := hit_mem hl hd k (n + 1) y
  rw [abs_mul, abs_of_nonneg a1]
  refine (mul_le_of_le_one_right (abs_nonneg _) a2).trans ((abs_sub _ _).trans ?_)
  have b1 := h (y + η)
  have b2 := h y
  have b3 := abs_add_le y η
  have b4 := mul_nonneg (abs_nonneg y) (abs_nonneg η)
  have b5 : C * (1 + |y + η|) ≤ C * ((1 + |η|) * (1 + |y|)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) C0
  linarith

/-- **Separation of opposite starting points.** -/
theorem apart {z : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hz : 0 < z) : ∃ c > 0, ∀ r > 0, ∀ l, Slow r l L B →
    mean l (mesh (8 * r)) 0 (8 * r) (-z) + c ≤ mean l (mesh (8 * r)) 0 (8 * r) z := by
  set C := 4 + (L + 1 / √(1 / 8)) * L with hC
  have C0 : 0 ≤ C := by positivity
  set e := min 2 (2 * z * Real.exp (-(C / 2))) with he
  have e0 : 0 < e := lt_min (by norm_num) (by positivity)
  have e2 : e ≤ 2 := min_le_left _ _
  have e3 : e * Real.exp (C / 2) ≤ 2 * z := by
    have a := mul_le_mul_of_nonneg_right (min_le_right 2 (2 * z * Real.exp (-(C / 2))))
      (Real.exp_pos (C / 2)).le
    refine a.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  set P := ⌈2 * (7 + 9 * B) / e⌉₊ with hP
  have P1 : 2 * (7 + 9 * B) / e ≤ P := Nat.le_ceil _
  have P0' : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) P1
  have P0 : 0 < P := by exact_mod_cast P0'
  have P2 : 8 + 9 * B ≤ 1 + P * (e / 2) := by rw [div_le_iff₀ e0] at P1; linarith
  set K := 1 + P * (e / 2) + z with hK
  have τ0 : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  set g := gaussianPDFReal 0 (1 / 2 : ℝ≥0) K
  have g0 : 0 < g := gaussianPDFReal_pos _ _ _ τ0
  refine ⟨1 / (2 * P) * (Real.exp (-(L ^ 2 / 2)) * (e / 2 * g) ^ 2), by positivity,
    fun r hr l h => ?_⟩
  have hl := h.nonneg
  have hd := mesh_ne (N := 8 * r) (by omega)
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  set d := mesh (8 * r)
  obtain ⟨n, hn⟩ : ∃ n, 8 * r - 4 * r = n + 1 := ⟨4 * r - 1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, 8 * r = N + 1 := ⟨8 * r - 1, by omega⟩
  -- bounds at the middle
  have s1 : ∑ i ∈ Finset.Ico (4 * r) (4 * r + (n + 1)), d i ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast
    rw [show 4 * r + (n + 1) = 8 * r by omega, mesh_sum (by omega), div_le_one (by push_cast; positivity)]
    push_cast; linarith
  have s2 : ∑ i ∈ Finset.Ico (4 * r) (4 * r + (n + 1)), l i * d i ≤ B := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
      mul_nonneg (hl i) (d i).2) h.sum
    have := Finset.mem_Ico.1 hi
    exact Finset.mem_range.2 (by omega)
  have q1 : mean l d (4 * r) (n + 1) 1 ≤ 6 + 8 * B := by
    have a := gone_le hl hd s1 s2 1
    have b := hit_half hl hd (4 * r) n (zero_le_one (α := ℝ))
    rw [abs_one] at a
    unfold mean
    rw [div_le_iff₀ (hit_pos hl hd _ _ _)]
    nlinarith
  have q2 : 6 + 8 * B + 1 ≤ mean l d (4 * r) (n + 1) (1 + P * (e / 2)) := by
    have a := le_gone hl hd s1 s2 (by positivity : 0 ≤ 1 + P * (e / 2))
    have b := (hit_mem hl hd (4 * r) (n + 1) (1 + P * (e / 2))).2
    have c := hit_pos hl hd (4 * r) n (1 + P * (e / 2))
    unfold mean
    rw [le_div_iff₀ c]
    nlinarith
  obtain ⟨i, hi, gap⟩ := one_gap (q := mean l d (4 * r) (n + 1)) (e := e) P0 (by linarith)
  set y := 1 + i * (e / 2) with hy
  have y1 : 1 ≤ y := by have : (0 : ℝ) ≤ i * (e / 2) := by positivity
                        linarith
  have y2 : y ≤ 1 + P * (e / 2) := by
    have : (i : ℝ) ≤ P := by exact_mod_cast hi.le
    simp only [hy]; gcongr
  have y3 : 1 + ((i + 1 : ℕ) : ℝ) * (e / 2) = y + e / 2 := by rw [hy]; push_cast; ring
  rw [y3] at gap
  set J := Icc (y - e / 2) y
  set ind : ℝ → ℝ := J.indicator fun _ => 1 with hind
  have im : Measurable ind := measurable_const.indicator measurableSet_Icc
  have i0 : ∀ x, 0 ≤ ind x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have i1 : ∀ x, ind x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le_one) x
  have ig : Grow ind := .bdd im (C := 1) fun x => by rw [abs_of_nonneg (i0 x)]; exact i1 x
  have root : ∀ x, √(ind x) = ind x := fun x => by
    by_cases hx : x ∈ J
    · simp only [ind]; rw [indicator_of_mem hx]; simp
    · simp only [ind]; rw [indicator_of_notMem hx]; simp
  have mm := mean_mono hl hd (4 * r) n
  have F : Lip 1 (full l d (8 * r) (4 * r)) := run_lip hl d lip_abs _ _
  -- the mass of the interval
  have low := pull_root hl hd F im i0 i1 (4 * r) 0 (-z)
  simp only [root] at low
  have t1 : ∑ i ∈ Finset.Ico 0 (0 + 4 * r), d i = 1 / 2 := by
    rw [← NNReal.coe_inj]; push_cast
    rw [mesh_sum (by omega)]; push_cast; field_simp; ring
  have t2 : ∑ i ∈ Finset.Ico 0 (0 + 4 * r), l i ^ 2 * (d i : ℝ) ≤ L ^ 2 / 2 := by
    have a : ∀ i ∈ Finset.Ico 0 (0 + 4 * r), l i ^ 2 * (d i : ℝ) ≤ L ^ 2 * d i := fun i hi => by
      have := Finset.mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl i) (h.le i (by omega)) 2) (d i).2
    refine (Finset.sum_le_sum a).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, mesh_sum (by omega)]; push_cast; field_simp; ring
  rw [t1] at low
  have mass := heat_low τ0 im i0 i1 (a := y - e / 2) (b := y) (K := K) (x := -z) (by linarith)
    (by linarith) (by linarith) fun x hx => by simp only [ind]; exact indicator_of_mem hx _
  have e4 : y - (y - e / 2) = e / 2 := by ring
  rw [e4] at mass
  have pl : Real.exp (-(L ^ 2 / 2)) * (e / 2 * g) ^ 2 ≤
      pull l d (full l d (8 * r) (4 * r)) ind 0 (4 * r) (-z) := by
    have a := (pow_le_pow_left₀ (by positivity) mass 2).trans low
    have b := pow_pos (mul_pos (half_pos e0) g0) 2
    have p0 : 0 ≤ pull l d (full l d (8 * r) (4 * r)) ind 0 (4 * r) (-z) :=
      (pos_of_mul_pos_right (b.trans_le a) (Real.exp_pos _).le).le
    have c := a.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 t2) p0)
    have k := mul_le_mul_of_nonneg_left c (Real.exp_pos (-(L ^ 2 / 2))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at k
  -- the shift
  have car := carry hl hd (N := 8 * r) (t := 4 * r) (by omega) C0 e0.le (fun k hk => h.semi hr hL hk)
    (4 * r) 0 (by omega) (-z)
  rw [hn] at car
  have cmp := pull_mono' hl hd F.short (φ := fun x => 1 / (2 * P) * ind x + 0 * ind x)
    (by
      have e5 : (fun x => 1 / (2 * (P : ℝ)) * ind x + 0 * ind x) = fun x => 1 / (2 * P) * ind x := by
        ext x; ring
      rw [e5]
      exact .bdd (im.const_mul _) (C := 1 / (2 * P)) fun x => by
        rw [abs_mul, abs_of_nonneg (i0 x), abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (i1 x))
    (gap_grow hl hd (4 * r) n e) (fun x => by
      have a := hit_mem hl hd (4 * r) (n + 1) x
      by_cases hx : x ∈ J
      · simp only [ind]; rw [indicator_of_mem hx]
        have b := hit_half hl hd (4 * r) n (x := x) (by linarith [hx.1])
        have c1 := mm (by linarith [hx.1] : y + e / 2 ≤ x + e)
        have c2 := mm hx.2
        have c3 : 1 / (P : ℝ) ≤ mean l d (4 * r) (n + 1) (x + e) - mean l d (4 * r) (n + 1) x := by
          linarith
        have c4 := mul_le_mul c3 b (by norm_num) ((by positivity : (0 : ℝ) ≤ 1 / P).trans c3)
        refine le_trans (le_of_eq ?_) c4
        ring
      · simp only [ind]; rw [indicator_of_notMem hx]
        have c1 := mm (by linarith : x ≤ x + e)
        have := mul_nonneg (sub_nonneg.2 c1) a.1
        simpa using this) (4 * r) 0 (-z)
  rw [pull_comb hl hd F.short ig ig] at cmp
  have tot := cmp.trans car
  rw [Nat.sub_zero] at tot
  -- the size of the first shift
  have pr : ∏ i ∈ Finset.Ico 0 (4 * r), (1 + C * (d i : ℝ)) ≤ Real.exp (C / 2) := by
    have a : ∏ i ∈ Finset.Ico 0 (4 * r), (1 + C * (d i : ℝ)) ≤
        ∏ i ∈ Finset.Ico 0 (4 * r), Real.exp (C * d i) :=
      Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by
        linarith [Real.add_one_le_exp (C * (d i : ℝ))]
    refine a.trans (le_of_eq ?_)
    rw [← Real.exp_sum, ← Finset.mul_sum, mesh_sum (by omega)]
    congr 1; push_cast; field_simp; ring
  have pr1 : (0 : ℝ) ≤ ∏ i ∈ Finset.Ico 0 (4 * r), (1 + C * (d i : ℝ)) :=
    Finset.prod_nonneg fun i _ => by positivity
  set η := e * ∏ i ∈ Finset.Ico 0 (4 * r), (1 + C * (d i : ℝ))
  have η0 : 0 ≤ η := by positivity
  have η1 : η ≤ 2 * z := (mul_le_mul_of_nonneg_left pr e0.le).trans e3
  have mz : Monotone (mean l d 0 (8 * r)) := by rw [hN]; exact mean_mono hl hd 0 N
  have f1 := mz (by linarith : -z + η ≤ z)
  have f2 := mz (by linarith : -z ≤ -z + η)
  have f3 := (hit_mem hl hd 0 (8 * r) (-z)).2
  have f4 := mul_le_of_le_one_right (sub_nonneg.2 f2) f3
  have f5 := mul_le_mul_of_nonneg_left pl (by positivity : (0 : ℝ) ≤ 1 / (2 * P))
  linarith

end GaussianRounds
