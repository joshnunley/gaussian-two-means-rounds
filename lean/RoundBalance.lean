import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

theorem signMoments {m a : ℝ} (ha : 0 < a) (he : a^2 = 1-m^2) :
    (1+m)/2*((1-m)/a) + (1-m)/2*((-1-m)/a) = 0 ∧
    (1+m)/2*((1-m)/a)^2 + (1-m)/2*((-1-m)/a)^2 = 1 := by
  constructor
  · field_simp
    ring
  · field_simp
    linarith

/-- B is E[S B₁], Q is the integrated squared predictor under γ,
and D is the integral of γ. -/
theorem derivativeIdentity {a m B x Q D : ℝ} (ha : a^2 = 1-m^2) :
    -a^2*x + m*(B+Q-D) = -(x+m*D-m*(m*x+B+Q)) := by
  rw [ha]
  ring

theorem reflectionProduct (p n m : ℝ) :
    p-n-m*(p+n) = 2*(p*((1-m)/2)-n*((1+m)/2)) := by ring

theorem strictDerivative {a m x V c : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hl : c*m ≤ x) (he : a^3*V = -x) :
    V ≤ -c*m := by
  apply le_of_mul_le_mul_left _ (show 0 < a^3 by positivity)
  have h : a^3 ≤ 1 := pow_le_one₀ ha.le hu
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hc hm), he, hl]

theorem uniformImbalance {m c Loss : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1) (hc : 0 ≤ c)
    (hl : c*(min m (1/2))^2 ≤ Loss) : c/4*m^2 ≤ Loss := by
  rcases le_total m (1/2) with h|h
  · rw [min_eq_left h] at hl
    linarith only [hl, mul_nonneg hc (sq_nonneg m)]
  · rw [min_eq_right h] at hl
    linarith only [hl, mul_le_mul_of_nonneg_left (show m^2 ≤ 1 from pow_le_one₀ hm hu) hc]

theorem signTransfer {a m Y P B K : ℝ} (ha : 0 < a)
    (score : (P-m*Y)/a = B) (hy : |Y| ≤ K) :
    |a*B| ≤ |P|+|m| * K := by
  rw [div_eq_iff ha.ne', mul_comm B] at score
  rw [← score]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

end GaussianRounds

#print axioms GaussianRounds.signMoments
#print axioms GaussianRounds.derivativeIdentity
#print axioms GaussianRounds.reflectionProduct
#print axioms GaussianRounds.strictDerivative
#print axioms GaussianRounds.uniformImbalance
#print axioms GaussianRounds.signTransfer
