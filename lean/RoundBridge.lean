import RoundCoarse

/-! Fine Gaussian increments made from coarse ones and the seed. The path inside each coarse step is a
Gaussian bridge drawn from the seed, so the first coarse steps determine the first fine steps. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

/-- Cuts of the fine grid, in increasing order. -/
structure Cut (q : ℕ → ℕ) (J n : ℕ) : Prop where
  zero : q 0 = 0
  last : q J = n
  inc : ∀ j < J, q j < q (j + 1)

variable {q : ℕ → ℕ} {J n : ℕ}

lemma Cut.mono (h : Cut q J n) : ∀ i j, i ≤ j → j ≤ J → q i ≤ q j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j hij ih => exact fun hj => (ih (by omega)).trans (h.inc j hj).le

/-- Every fine step lies in one coarse step. -/
lemma Cut.find (h : Cut q J n) {i : ℕ} (hi : i < n) : ∃ j < J, q j ≤ i ∧ i < q (j + 1) := by
  have a := Nat.findGreatest_spec (P := fun j => q j ≤ i) (Nat.zero_le J)
    (by rw [h.zero]; exact Nat.zero_le _)
  have b := Nat.findGreatest_le (P := fun j => q j ≤ i) J
  set j := Nat.findGreatest (fun j => q j ≤ i) J
  have jJ : j < J := by
    refine b.lt_of_ne fun c => ?_
    rw [c, h.last] at a; omega
  refine ⟨j, jJ, a, ?_⟩
  by_contra c
  exact absurd (Nat.le_findGreatest (P := fun j => q j ≤ i) jJ (not_lt.1 c)) (Nat.not_succ_le_self j)

/-- The coarse step of a fine step. -/
def Cut.blk (h : Cut q J n) (i : Fin n) : Fin J := ⟨(h.find i.2).choose, (h.find i.2).choose_spec.1⟩

lemma Cut.blk_spec (h : Cut q J n) (i : Fin n) : q (h.blk i) ≤ i ∧ (i : ℕ) < q (h.blk i + 1) :=
  (h.find i.2).choose_spec.2

lemma Cut.blk_iff (h : Cut q J n) (i : Fin n) (j : Fin J) :
    h.blk i = j ↔ (i : ℕ) ∈ Finset.Ico (q j) (q (j + 1)) := by
  have a := h.blk_spec i
  rw [Finset.mem_Ico]
  refine ⟨fun e => e ▸ a, fun b => ?_⟩
  by_contra c
  rcases lt_or_gt_of_ne (fun d : (h.blk i).1 = j.1 => c (Fin.ext d)) with d | d
  · have := h.mono (h.blk i + 1) j d j.2.le; omega
  · have := h.mono (j + 1) (h.blk i) d (h.blk i).2.le; omega

/-- Number of fine steps in a coarse one. -/
def width (q : ℕ → ℕ) (j : ℕ) : ℝ := (q (j + 1) : ℝ) - q j

lemma Cut.width_pos (h : Cut q J n) (j : Fin J) : 0 < width q j :=
  sub_pos.2 (by exact_mod_cast h.inc j j.2)

lemma Cut.count (h : Cut q J n) (j : Fin J) :
    ∑ i : Fin n, (if h.blk i = j then 1 else 0 : ℝ) = width q j := by
  have hb : q (j + 1) ≤ n := h.last ▸ h.mono (j + 1) J j.2 le_rfl
  rw [width, ← ind_sum (h.inc j j.2).le hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ind_eq (h.inc j j.2).le]
  simp only [h.blk_iff]

/-- Coefficients of the bridges. -/
def coef (h : Cut q J n) (i : Fin n) : Fin n ⊕ Fin J → ℝ
  | .inl l => (if i = l then 1 else 0) - if h.blk l = h.blk i then 1 / width q (h.blk i) else 0
  | .inr j => if h.blk i = j then 1 / width q (h.blk i) else 0

/-- Variances of the seed variables and of the coarse increments. -/
def vars (q : ℕ → ℕ) (n : ℕ) : Fin n ⊕ Fin J → ℝ≥0
  | .inl l => mesh n l
  | .inr j => (width q j / n).toNNReal

lemma coef_law (h : Cut q J n) : MeasurePreserving
    (fun (x : Fin n ⊕ Fin J → ℝ) i => ∑ l, coef h i l * x l)
    (Measure.pi fun l => gau (vars q n l)) (Measure.pi fun i : Fin n => gau (mesh n i)) := by
  classical
  refine linear_law _ _ _ fun i l => ?_
  rw [Fintype.sum_sum_type]
  have w := h.width_pos (h.blk i)
  have w' := h.width_pos (h.blk l)
  have s1 : ∑ a : Fin n, coef h i (.inl a) * coef h l (.inl a) * (vars (J := J) q n (.inl a) : ℝ) =
      1 / n * ((if i = l then 1 else 0) -
        if h.blk i = h.blk l then 1 / width q (h.blk l) else 0) := by
    have e : ∀ a : Fin n, coef h i (.inl a) * coef h l (.inl a) * (vars (J := J) q n (.inl a) : ℝ) =
        1 / n * ((if i = a then (if l = a then 1 else 0) -
          (if h.blk a = h.blk l then 1 / width q (h.blk l) else 0) else 0) -
          1 / width q (h.blk i) * ((if l = a then (if h.blk a = h.blk i then 1 else 0) else 0) -
            (if h.blk a = h.blk i then 1 else 0) *
              (if h.blk i = h.blk l then 1 / width q (h.blk l) else 0))) := by
      intro a
      simp only [coef, vars, mesh_coe]
      by_cases b1 : h.blk a = h.blk i
      · simp only [b1, if_true]
        split_ifs <;> ring
      · have : i ≠ a := fun c => b1 (c ▸ rfl)
        simp only [b1, this, if_false, ite_self]
        ring
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h.count, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    by_cases b : h.blk i = h.blk l
    · have b' := b.symm
      simp only [b, if_true, eq_comm (a := l) (b := i)]
      field_simp; ring
    · have b' : ¬ h.blk l = h.blk i := fun c => b c.symm
      simp only [b, b', if_false, eq_comm (a := l) (b := i)]
      ring
  have s2 : ∑ j : Fin J, coef h i (.inr j) * coef h l (.inr j) * (vars q n (.inr j) : ℝ) =
      1 / n * if h.blk i = h.blk l then 1 / width q (h.blk l) else 0 := by
    have e : ∀ j : Fin J, coef h i (.inr j) * coef h l (.inr j) * (vars q n (.inr j) : ℝ) =
        if h.blk i = j then (if h.blk l = j then 1 / width q (h.blk l) else 0) * (1 / n) else 0 := by
      intro j
      have := h.width_pos j
      simp only [coef, vars]
      rw [Real.coe_toNNReal _ (by positivity)]
      by_cases b : h.blk i = j
      · subst b
        simp only [if_true]
        split_ifs
        · field_simp
        · ring
      · simp only [b, if_false, zero_mul]
    simp_rw [e]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), mul_comm]
    simp only [eq_comm (a := h.blk l) (b := h.blk i)]
  rw [s1, s2, mesh_coe]
  split_ifs <;> ring

/-- The coarse schedule. -/
def coarse (q : ℕ → ℕ) (n : ℕ) (j : ℕ) : Matrix (Fin 1) (Fin 1) ℝ := even n (q j)

lemma coarse_step (j : ℕ) : coarse q n (j + 1) - coarse q n j = (width q j / n) • 1 := by
  unfold coarse even width; rw [← sub_smul]; congr 1; ring

lemma coarse_schedule (h : Cut q J n) (hn : 0 < n) : Access.Schedule J (coarse q n) where
  zero := by simp [coarse, even, h.zero]
  one := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [coarse, even, h.last, div_self this, one_smul]
  mono j hj := by
    rw [coarse_step]
    exact PosSemidef.one.smul (div_nonneg (h.width_pos ⟨j, hj⟩).le (by positivity))

lemma coarse_read (h : Cut q J n) (j : Fin J) : MeasurePreserving (fun x : Fin 1 → ℝ => x 0)
    (Access.gauss (coarse q n (j + 1) - coarse q n j)) (gau (width q j / n).toNNReal) := by
  have w := h.width_pos j
  have psd : (coarse q n (j + 1) - coarse q n j).PosSemidef := by
    rw [coarse_step]; exact PosSemidef.one.smul (by positivity)
  have a := gauss_lift psd
  have e : (coarse q n (j + 1) - coarse q n j) 0 0 = width q j / n := by
    rw [coarse_step]; simp
  rw [e] at a
  refine ⟨measurable_pi_apply 0, ?_⟩
  rw [← a.map_eq, Measure.map_map (measurable_pi_apply 0) a.measurable]
  exact Measure.map_id

/-- **Fine increments from coarse ones.** -/
theorem exists_bridge (h : Cut q J n) : ∃ Φ : Access.Input 1 J → Access.Input 1 n,
    MeasurePreserving Φ (Access.inputs J (coarse q n)) (Access.inputs n (even n)) ∧
      (∀ j ≤ J, (Access.before 1 n (q j)).comap Φ ≤ Access.before 1 J j) ∧
        ∀ p, ∑ i, (Φ p).2 i 0 = ∑ j, p.2 j 0 := by
  classical
  obtain ⟨σ, ms, ls⟩ := Measure.exists_measurable_map_eq
    ((volume : Measure unitInterval).prod (Measure.pi fun i : Fin n => gau (mesh n i)))
  have pσ : MeasurePreserving σ (volume : Measure unitInterval) _ := ⟨ms, ls⟩
  set E := (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin J => ℝ).symm with hE
  set L : (Fin n ⊕ Fin J → ℝ) → Fin n → ℝ := fun x i => ∑ l, coef h i l * x l with hL
  set Φ : Access.Input 1 J → Access.Input 1 n := fun p =>
    ((σ p.1).1, fun i _ => L (E ((σ p.1).2, fun j => p.2 j 0)) i) with hΦ
  have val : ∀ p i k, (Φ p).2 i k = ∑ l : Fin n, coef h i (.inl l) * (σ p.1).2 l +
      p.2 (h.blk i) 0 * (1 / width q (h.blk i)) := by
    intro p i k
    simp only [Φ, L]
    rw [Fintype.sum_sum_type]
    congr 1
    have : ∀ j : Fin J, coef h i (.inr j) * E ((σ p.1).2, fun j => p.2 j 0) (.inr j) =
        if h.blk i = j then p.2 j 0 * (1 / width q (h.blk i)) else 0 := fun j => by
      have : E ((σ p.1).2, fun j => p.2 j 0) (.inr j) = p.2 j 0 := rfl
      rw [this]
      simp only [coef]
      split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  refine ⟨Φ, ?_, fun j hj => ?_, fun p => ?_⟩
  · have p1 := measurePreserving_pi (fun j : Fin J => Access.gauss (coarse q n (j + 1) - coarse q n j))
      (fun j : Fin J => gau (width q j / n).toNNReal) fun j => coarse_read h j
    have p2 := pσ.prod p1
    have p3 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := unitInterval) (β := Fin n → ℝ)
        (γ := Fin J → ℝ)) (((volume : Measure unitInterval).prod
          (Measure.pi fun i : Fin n => gau (mesh n i))).prod
            (Measure.pi fun j : Fin J => gau (width q j / n).toNNReal)) _ :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    have p4 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin n ⊕ Fin J => ℝ)
      fun l => gau (vars q n l)
    have p5 := measurePreserving_pi (fun i : Fin n => gau (mesh n i))
      (fun i : Fin n => Access.gauss (even n (i + 1) - even n i)) fun i => by
        have a := gauss_lift ((even_schedule (Nat.zero_lt_of_lt i.2)).mono i i.2)
        have e : ((even n (i + 1) - even n i) 0 0).toNNReal = mesh n i := by
          rw [even_step]
          refine NNReal.eq ?_
          rw [mesh_coe]; simp
        rwa [e] at a
    have p6 := (MeasurePreserving.id (volume : Measure unitInterval)).prod
      (p5.comp ((coef_law h).comp p4))
    exact p6.comp (p3.comp p2)
  · unfold Access.before
    rw [MeasurableSpace.comap_comp]
    refine Measurable.comap_le ?_
    have s := seed_meas J j
    have m : Measurable[Access.before 1 J j] fun p : Access.Input 1 J =>
        fun i : {i : Fin n // i.1 < q j} => (Φ p).2 i := by
      refine @measurable_pi_lambda _ _ _ (Access.before 1 J j) _ _ fun i => ?_
      refine @measurable_pi_lambda _ _ _ (Access.before 1 J j) _ _ fun k => ?_
      simp_rw [val]
      have b : (h.blk i.1).1 < j := by
        by_contra c
        have := h.mono j (h.blk i.1) (not_lt.1 c) (h.blk i.1).2.le
        have := (h.blk_spec i.1).1
        have := i.2
        omega
      have a1 : Measurable fun s : unitInterval => ∑ l : Fin n, coef h i.1 (.inl l) * (σ s).2 l := by
        fun_prop
      exact (a1.comp s).add (((measurable_pi_apply 0).comp (inc_meas (h.blk i.1) b)).mul_const _)
    exact ((measurable_fst.comp ms).comp s).prodMk m
  · simp_rw [val]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have z : ∀ l : Fin n, ∑ i : Fin n, coef h i (.inl l) * (σ p.1).2 l = 0 := fun l => by
      rw [← Finset.sum_mul]
      have w := h.width_pos (h.blk l)
      have : ∑ i : Fin n, coef h i (.inl l) = 0 := by
        simp only [coef]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        have c : ∀ i : Fin n, (if h.blk l = h.blk i then 1 / width q (h.blk i) else 0) =
            (if h.blk i = h.blk l then 1 else 0) * (1 / width q (h.blk l)) := fun i => by
          by_cases b : h.blk l = h.blk i
          · rw [if_pos b, if_pos b.symm, b, one_mul]
          · rw [if_neg b, if_neg (fun c => b c.symm), zero_mul]
        simp_rw [c]
        rw [← Finset.sum_mul, h.count, mul_one_div_cancel w.ne', sub_self]
      rw [this, zero_mul]
    rw [Finset.sum_eq_zero fun l _ => z l, zero_add]
    have c : ∀ i : Fin n, p.2 (h.blk i) 0 * (1 / width q (h.blk i)) =
        ∑ j : Fin J, (if h.blk i = j then 1 else 0) * (p.2 j 0 * (1 / width q j)) := fun i => by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp_rw [c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have w := h.width_pos j
    rw [← Finset.sum_mul, h.count]
    field_simp

end GaussianRounds
