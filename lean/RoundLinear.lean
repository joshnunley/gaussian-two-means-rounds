import RoundLower
import AccessSums

/-! Linear maps between products of centered Gaussian laws, and their use to move the prediction problem of
one schedule to a fine uniform grid. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

/-- The first absolute moment is at most the root of the second. -/
lemma first_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : ∫ ω, |f ω| ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) := by
  refine Real.le_sqrt_of_sq_le ?_
  have i := (hf.integrable (by norm_num)).abs
  set c := ∫ ω, |f ω| ∂μ
  have a : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have e : ∀ ω, (|f ω| - c) ^ 2 = f ω ^ 2 - (2 * c * |f ω| - c ^ 2) := fun ω => by
    rw [← sq_abs (f ω)]; ring
  have i1 : Integrable (fun ω => 2 * c * |f ω| - c ^ 2) μ := (i.const_mul _).sub (integrable_const _)
  simp only [e] at a
  rw [integral_sub hf.integrable_sq i1, integral_sub (i.const_mul _) (integrable_const _),
    integral_const_mul, integral_const] at a
  simp only [probReal_univ, one_smul] at a
  change 0 ≤ _ - (2 * c * c - c ^ 2) at a
  linarith

section linear
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Characteristic integral of independent centered Gaussian coordinates. -/
lemma char_pi (v : ι → ℝ≥0) (a : ι → ℝ) :
    ∫ x, Complex.exp ((x ⬝ᵥ a : ℝ) * Complex.I) ∂(Measure.pi fun i => gau (v i)) =
      Complex.exp (-((∑ i, v i * a i ^ 2 : ℝ) : ℂ) / 2) := by
  have h : ∀ x : ι → ℝ, Complex.exp ((x ⬝ᵥ a : ℝ) * Complex.I) =
      ∏ i, Complex.exp ((a i : ℂ) * x i * Complex.I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (f := fun i (y : ℝ) => Complex.exp ((a i : ℂ) * y * Complex.I))]
  have h1 : ∀ i, ∫ y, Complex.exp ((a i : ℂ) * y * Complex.I) ∂(gau (v i)) =
      Complex.exp (-((v i * a i ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    have := charFun_gaussianReal (μ := 0) (v := v i) (a i)
    rw [charFun_apply_real] at this
    unfold gau
    rw [this]
    congr 1
    push_cast; ring
  simp_rw [h1]
  rw [← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [neg_div]

/-- **A linear map with orthogonal rows** sends independent Gaussian coordinates to independent
Gaussian coordinates. -/
theorem linear_law [DecidableEq κ] (v : ι → ℝ≥0) (w : κ → ℝ≥0) (A : κ → ι → ℝ)
    (h : ∀ j l, ∑ i, A j i * A l i * v i = if j = l then (w j : ℝ) else 0) :
    MeasurePreserving (fun (x : ι → ℝ) j => ∑ i, A j i * x i) (Measure.pi fun i => gau (v i))
      (Measure.pi fun j => gau (w j)) := by
  have m : Measurable fun (x : ι → ℝ) j => ∑ i, A j i * x i := by fun_prop
  refine ⟨m, ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := Measure.pi fun i => gau (v i)) m.aemeasurable
  refine Access.Exposure.ext_vec fun t => ?_
  rw [integral_map m.aemeasurable (Access.Exposure.continuous_vec_char t).aestronglyMeasurable, char_pi]
  have e : ∀ x : ι → ℝ, (fun j => ∑ i, A j i * x i) ⬝ᵥ t = x ⬝ᵥ fun i => ∑ j, A j i * t j := by
    intro x
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [char_pi]
  congr 4
  have e1 : ∀ i, (v i : ℝ) * (∑ j, A j i * t j) ^ 2 =
      ∑ j, ∑ l, t j * t l * (A j i * A l i * v i) := fun i => by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- First absolute moment of a combination of independent Gaussian coordinates. -/
lemma abs_comb (v : ι → ℝ≥0) (a : ι → ℝ) :
    MemLp (fun x : ι → ℝ => ∑ i, a i * x i) 2 (Measure.pi fun i => gau (v i)) ∧
      ∫ x, (∑ i, a i * x i) ^ 2 ∂(Measure.pi fun i => gau (v i)) = ∑ i, a i ^ 2 * v i ∧
      ∫ x, |∑ i, a i * x i| ∂(Measure.pi fun i => gau (v i)) ≤ √(∑ i, a i ^ 2 * v i) := by
  have w0 : 0 ≤ ∑ i, a i ^ 2 * (v i : ℝ) := Finset.sum_nonneg fun i _ => by positivity
  have mp := linear_law (κ := Unit) v (fun _ => (∑ i, a i ^ 2 * (v i : ℝ)).toNNReal) (fun _ => a)
    fun j l => by
      rw [if_pos (Subsingleton.elim _ _), Real.coe_toNNReal _ w0]
      exact Finset.sum_congr rfl fun i _ => by ring
  have ev := measurePreserving_eval (fun _ : Unit => gau (∑ i, a i ^ 2 * (v i : ℝ)).toNNReal) ()
  have mc := ev.comp mp
  have e : Function.eval () ∘ (fun (x : ι → ℝ) (_ : Unit) => ∑ i, a i * x i) =
      fun x => ∑ i, a i * x i := rfl
  rw [e] at mc
  have l2 : MemLp (fun x : ℝ => x) 2 (gau (∑ i, a i ^ 2 * (v i : ℝ)).toNNReal) :=
    memLp_id_gaussianReal 2
  have lp : MemLp (fun x : ι → ℝ => ∑ i, a i * x i) 2 (Measure.pi fun i => gau (v i)) :=
    l2.comp_measurePreserving mc
  have sq : ∫ x, (∑ i, a i * x i) ^ 2 ∂(Measure.pi fun i => gau (v i)) = ∑ i, a i ^ 2 * v i := by
    have a1 := integral_map (μ := Measure.pi fun i => gau (v i)) mc.measurable.aemeasurable
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [mc.map_eq] at a1
    rw [← a1]
    have a2 := variance_fun_id_gaussianReal (μ := 0) (v := (∑ i, a i ^ 2 * (v i : ℝ)).toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable, Real.coe_toNNReal _ w0] at a2
    simpa [integral_id_gaussianReal] using a2
  refine ⟨lp, sq, ?_⟩
  rw [← sq]
  exact first_le lp

end linear

end GaussianRounds
