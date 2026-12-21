import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Real MeasureTheory
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A squared-norm price, expressed on a finite orthogonal resolution. -/
def charge (n : ℕ) (k : ℕ → ℝ) (x : ℕ → E) :=
  ∑ i ∈ range n, k i * ‖x i‖ ^ 2

theorem priceSquare (x y : E) {k R : ℝ} (h : k*R = 1) :
    k*‖x‖^2 + R*‖y‖^2 - 2*inner ℝ x y = k*‖x - R • y‖^2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  linear_combination (2*inner ℝ x y - R*‖y‖^2)*h

omit [InnerProductSpace ℝ E] in
theorem minCharge (n : ℕ) (k : ℕ → ℝ) (x : ℕ → E) (h : ∀ i, k 0 ≤ k i) :
    k 0 * (∑ i ∈ range n, ‖x i‖ ^ 2) ≤ charge n k x := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem duality (n : ℕ) (k R : ℕ → ℝ) (x y : ℕ → E) (h : ∀ i, k i * R i = 1) :
    charge n k x + charge n R y - 2 * (∑ i ∈ range n, inner ℝ (x i) (y i)) =
    charge n k (fun i => x i - R i • y i) := by
  unfold charge
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => priceSquare _ _ (h i)

theorem dualBound (n : ℕ) (k R : ℕ → ℝ) (x y : ℕ → E)
    (h : ∀ i, k i * R i = 1) (hm : ∀ i, k 0 ≤ k i) :
    k 0 * (∑ i ∈ range n, ‖x i - R i • y i‖^2) + 2 * (∑ i ∈ range n, inner ℝ (x i) (y i))
    ≤ charge n k x + charge n R y := by
  rw [← le_sub_iff_add_le, duality n k R x y h]
  exact minCharge _ _ _ hm

end GaussianRounds

#print axioms GaussianRounds.priceSquare
#print axioms GaussianRounds.minCharge
#print axioms GaussianRounds.duality
#print axioms GaussianRounds.dualBound
