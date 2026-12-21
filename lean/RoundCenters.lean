import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem assignedRow (x c : E) :
    ‖x‖^2 - ‖x-c‖^2 = 2*inner ℝ c x - ‖c‖^2 := by
  rw [norm_sub_sq_real, real_inner_comm x c]
  ring

theorem predictionError (c b q : E) (t : ℝ) (hq : ‖q‖ = 1) :
    ‖c-b-t • q‖^2 =
      ‖c‖^2 - 2*inner ℝ c b + ‖b‖^2
      - 2*t*(inner ℝ c q-inner ℝ b q) + t^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, inner_sub_left,
      norm_smul, hq, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Scalar score parameterization of centers on a common oriented line. -/
theorem affineCenter (b q : E) (t : ℝ) (hq : ‖q‖ = 1) :
    inner ℝ (b + t • q) q = inner ℝ b q + t := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hq]
  ring

theorem assignedIdentity (cp cm b q : E) (p w tp tm h : ℝ)
    (hq : ‖q‖ = 1) (hw : p+w=1) (hz : p*tp+w*tm=0)
    (ht : p*tp^2+w*tm^2=1) :
    ‖b‖^2+h^2 - (p*‖cp-b-(tp*h) • q‖^2 + w*‖cm-b-(tm*h) • q‖^2)
    = p*(2*inner ℝ cp b - ‖cp‖^2) + w*(2*inner ℝ cm b - ‖cm‖^2)
      + 2*h*(p*tp*inner ℝ cp q+w*tm*inner ℝ cm q) := by
  rw [predictionError cp b q _ hq, predictionError cm b q _ hq]
  linear_combination -‖b‖^2 * hw - h^2 * ht - 2*h*inner ℝ b q * hz

theorem penaltyBound {p w d e G b h : ℝ} (hp : 0 < p) (hw : 0 ≤ w)
    (hG : G = b + h^2 - (p*d^2 + w*e^2)) :
    d^2 ≤ (b+h^2-G)/p := by
  rw [le_div_iff₀ hp]
  linarith only [hG,mul_nonneg hw (sq_nonneg e)]

theorem testExcess (A m u d : ℝ) :
    (d+u^2+A^2-2*A*m) - (d-m^2) = u^2+(A-m)^2 := by ring

end GaussianRounds

#print axioms GaussianRounds.assignedRow
#print axioms GaussianRounds.predictionError
#print axioms GaussianRounds.affineCenter
#print axioms GaussianRounds.assignedIdentity
#print axioms GaussianRounds.penaltyBound
#print axioms GaussianRounds.testExcess
