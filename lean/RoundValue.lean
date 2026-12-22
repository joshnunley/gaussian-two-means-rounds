import RoundOptimum

/-! The optimal value exceeds `u`, and it is also the limit of the best sign score. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

/-- A known shift by `u` is a feasible displacement. Its absolute moment is at most any total cost. -/
theorem shift_le (hR : Rate R) (u : ℝ) : ∫ x, |x + u| ∂(gau 1) ≤ total u R := by
  set W := canon 1 (mesh 1)
  set S : (Fin 1 → ℝ) → ℝ := fun ω => sgn (W.pos 1 ω + u)
  have hS : W.Sign S := Walk.sgn_sign ((Walk.pos_meas le_rfl).add_const u)
  have iP : Integrable (W.pos 1) (space 1 (mesh 1)) :=
    (Walk.pos_memLp le_rfl).integrable (by norm_num)
  have a1 : ∫ x, |x + u| ∂(gau 1) = ∫ ω, |W.pos 1 ω + u| ∂(space 1 (mesh 1)) := by
    have l := W.gl 0 one_pos
    have e : W.pos 1 = W.g 0 := by funext ω; simp [Walk.pos]
    have m1 : mesh 1 0 = 1 := by rw [← NNReal.coe_inj, mesh_coe]; simp
    have mg := (W.gm 0 one_pos).mono (W.le _) le_rfl
    rw [m1] at l
    rw [e, ← l, integral_map mg.aemeasurable (by fun_prop)]
  have a2 : ∫ ω, |W.pos 1 ω + u| ∂(space 1 (mesh 1)) =
      ∫ ω, S ω * W.pos 1 ω ∂(space 1 (mesh 1)) + u * ∫ ω, S ω ∂(space 1 (mesh 1)) := by
    rw [← integral_const_mul, ← integral_add (Walk.sign_int hS iP) (hS.int.const_mul u)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [S]
    rw [mul_comm u, ← mul_add, Walk.sgn_mul]
  set e := ∫ ω, S ω ∂(space 1 (mesh 1))
  have g0 : e ^ 2 ≤ W.Gam S 0 := by
    have b1 : ∫ ω, W.pred S 0 ω ∂(space 1 (mesh 1)) = e := by
      rw [integral_congr_ae (Walk.pred_ae hS 0)]
      exact integral_condExp (W.le 0)
    have i1 : Integrable (W.pred S 0) (space 1 (mesh 1)) :=
      Integrable.of_bound ((Walk.pred_meas S 0).mono (W.le 0) le_rfl).aestronglyMeasurable 1
        (Eventually.of_forall (Walk.pred_le S 0))
    have b2 : 0 ≤ ∫ ω, (W.pred S 0 ω - e) ^ 2 ∂(space 1 (mesh 1)) :=
      integral_nonneg fun _ => sq_nonneg _
    have q : ∀ ω, (W.pred S 0 ω - e) ^ 2 = W.pred S 0 ω ^ 2 - 2 * e * W.pred S 0 ω + e ^ 2 :=
      fun ω => by ring
    simp only [q] at b2
    have i2 : Integrable (fun ω => W.pred S 0 ω ^ 2 - 2 * e * W.pred S 0 ω) (space 1 (mesh 1)) :=
      (Walk.pred_sq_i S 0).sub (i1.const_mul _)
    rw [integral_add i2 (integrable_const _), integral_sub (Walk.pred_sq_i S 0) (i1.const_mul _),
      integral_const_mul, b1] at b2
    simp only [integral_const, probReal_univ, one_smul] at b2
    unfold Walk.Gam
    linarith
  have r0 := hR.pos 0 ⟨le_rfl, one_pos⟩
  have ld : R 0 * e ^ 2 ≤ W.load R S := by
    unfold Walk.load
    rw [Finset.sum_range_one, node_zero, zero_add, node_end one_pos]
    have h1 := hR.last
    have h0 := hR.le_zero (right_mem_Icc.2 zero_le_one)
    have := Walk.Gam_le (W := W) S 0
    nlinarith
  have a3 := score_le_value hR.toCone one_pos W hS
  have a4 := mul_le_mul_of_nonneg_left (inv_ge hR) (by positivity : 0 ≤ u ^ 2 / 2)
  have a5 : u * e ≤ u ^ 2 / 2 * (1 / R 0) + R 0 * e ^ 2 / 2 := by
    have : 0 ≤ (u - R 0 * e) ^ 2 / (2 * R 0) := by positivity
    have q : (u - R 0 * e) ^ 2 / (2 * R 0) = u ^ 2 / 2 * (1 / R 0) + R 0 * e ^ 2 / 2 - u * e := by
      field_simp; ring
    linarith
  rw [a1, a2]
  unfold Walk.score at a3
  unfold total
  linarith

/-- A Gaussian variable shifted by `u` has mean absolute value above `u`. -/
lemma shift_gt (u : ℝ) : u < ∫ x, |x + u| ∂(gau 1) := by
  have i1 : Integrable (fun x : ℝ => x + u) (gau 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).add (integrable_const u)
  have e : ∫ x, (x + u) ∂(gau 1) = u := by
    have i0 : Integrable (fun x : ℝ => x) (gau 1) :=
      (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
    rw [integral_add i0 (integrable_const u), integral_id_gaussianReal]; simp
  have p : 0 < ∫ x, (|x + u| - (x + u)) ∂(gau 1) := by
    rw [integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.2 (le_abs_self _)) (i1.abs.sub i1)]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Iio (-u)) fun x hx => ?_)
    · refine pos_iff_ne_zero.2 fun h => ?_
      have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
      simp at this
    · have hx' : x + u < 0 := by have := mem_Iio.1 hx; linarith
      rw [Function.mem_support, abs_of_neg hx']
      exact ne_of_gt (by linarith)
  rw [integral_sub i1.abs i1, e] at p
  linarith

/-- **The optimal value is above `u`.** -/
theorem best_gt (hu : 0 < u) : u < best u := by
  obtain ⟨R, hR, e⟩ := exists_best hu
  rw [← e]
  exact (shift_gt u).trans_le (shift_le hR.1 u)

section signs
variable {n d : ℕ}

/-- The norm of the signed sum of the rows, divided by their number. -/
def signScore (X : Matrix (Fin n) (Fin d) ℝ) (s : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * √(∑ j, (Xᵀ *ᵥ s) j ^ 2)

lemma pair_swap (X : Matrix (Fin n) (Fin d) ℝ) (s : Fin n → ℝ) (q : Matrix (Fin d) (Fin 1) ℝ) :
    ∑ i, s i * (X * q) i 0 = ∑ j, (Xᵀ *ᵥ s) j * q j 0 := by
  simp only [mul_apply, mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma col_sq {q : Matrix (Fin d) (Fin 1) ℝ} (hq : qᵀ * q = 1) : ∑ j, q j 0 ^ 2 = 1 := by
  have c := congrFun (congrFun hq 0) 0
  rw [mul_apply, one_apply_eq] at c
  rw [← c]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_apply, pow_two]

/-- The signs of the projections do at least as well as the direction. -/
lemma absScore_le_sign (X : Matrix (Fin n) (Fin d) ℝ) {q : Matrix (Fin d) (Fin 1) ℝ}
    (hq : qᵀ * q = 1) : absScore (X * q) ≤ signScore X fun i => sgn ((X * q) i 0) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a := pair_swap X (fun i => sgn ((X * q) i 0)) q
  simp only [Walk.sgn_mul] at a
  rw [a]
  have b := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => (Xᵀ *ᵥ fun i => sgn ((X * q) i 0)) j)
    fun j => q j 0
  rwa [col_sq hq, Real.sqrt_one, mul_one] at b

/-- The direction of a signed sum does at least as well as the signs. -/
lemma sign_le_absScore (hd : 1 ≤ d) (X : Matrix (Fin n) (Fin d) ℝ) {s : Fin n → ℝ}
    (hs : ∀ i, |s i| ≤ 1) : ∃ q : Matrix (Fin d) (Fin 1) ℝ, qᵀ * q = 1 ∧
      signScore X s ≤ absScore (X * q) := by
  set w := Xᵀ *ᵥ s
  set c := √(∑ j, w j ^ 2) with hc
  have s0 : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases (Real.sqrt_nonneg (∑ j, w j ^ 2)).eq_or_lt with h | h
  · refine ⟨Matrix.of fun j _ => if j = ⟨0, hd⟩ then 1 else 0, ?_, ?_⟩
    · ext i j
      rw [Subsingleton.elim i j, one_apply_eq, mul_apply]
      simp
    · rw [signScore, ← h, mul_zero]
      unfold absScore; positivity
  · have hc0 : c ≠ 0 := h.ne'
    have c2 : c ^ 2 = ∑ j, w j ^ 2 := Real.sq_sqrt s0
    refine ⟨Matrix.of fun j _ => w j / c, ?_, ?_⟩
    · ext i j
      rw [Subsingleton.elim i j, one_apply_eq, mul_apply]
      simp only [transpose_apply, of_apply]
      have e : ∀ k, w k / c * (w k / c) = w k ^ 2 / c ^ 2 := fun k => by ring
      simp only [e]
      rw [← Finset.sum_div, ← c2, div_self (pow_ne_zero 2 hc0)]
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have a := pair_swap X s (Matrix.of fun j _ => w j / c)
      simp only [of_apply] at a
      have b : ∑ j, w j * (w j / c) = c := by
        have e : ∀ k, w k * (w k / c) = w k ^ 2 / c := fun k => by ring
        simp only [e]
        rw [← Finset.sum_div, ← c2]; field_simp
      change c ≤ _
      calc c = _ := (a.trans b).symm
        _ ≤ _ := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs i))

end signs

/-- **Theorem 1 for signs.** The largest norm of a signed sum of the rows, divided by their number,
converges to the same optimal value, and the signs of the projections of the previous procedures
attain it to any fixed accuracy. -/
theorem sign_limit (hP : PressureFormula) (H : Curvature) (hu : 0 < u) {n d : ℕ → ℕ}
    (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k))
        {X | ∃ s : Fin (n k) → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ best u + ε ≤ signScore X s})
        atTop (𝓝 0) ∧
      ∃ (m : ℕ) (P : ∀ k, Access.Procedure Unit (n k) (d k) 1 1),
        Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k))
          {X | signScore X (fun i => sgn ((X * (P k).output m () X) i 0)) < best u - ε})
          atTop (𝓝 0) := by
  obtain ⟨h1, m, P, h2⟩ := absolute_score hP H hu hg hd hε
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
    fun k => measure_mono ?_, m, P, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => bot_le) fun k => measure_mono fun X hX => ?_⟩
  · rintro X ⟨s, hs, h⟩
    obtain ⟨q, hq, a⟩ := sign_le_absScore (hd k) X (s := s) fun i => by
      rcases hs i with e | e <;> rw [e] <;> norm_num
    exact ⟨q, hq, h.trans a⟩
  · rw [mem_ofPred_eq] at hX ⊢
    exact Or.inl ((absScore_le_sign X ((P k).orth _)).trans_lt hX)

end GaussianRounds

#print axioms GaussianRounds.best_gt
#print axioms GaussianRounds.sign_limit
