import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

open scoped Interval

theorem risingArea (a b g : ℝ) :
    (∫ t in a..b, g*(t-a)) = g/2*(b-a)^2 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (show IntervalIntegrable (fun t : ℝ => t) volume a b from continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem fallingArea (a b g : ℝ) :
    (∫ t in a..b, g*(b-t)) = g/2*(b-a)^2 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (show IntervalIntegrable (fun t : ℝ => t) volume a b from continuous_id.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem pairedAreas (a b u k M γ : ℝ) (he : γ*M = u^2*k) :
    (∫ t in a..b, u^2*k*(t-a)) + (∫ t in a..b, γ*M*(b-t)) = u^2*k*(b-a)^2 := by
  rw [risingArea, fallingArea, he]
  ring

theorem risingBound {f : ℝ → ℝ} {a b g : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b)
    (hl : ∀ t ∈ Set.Icc a b, g*(t-a) ≤ f t) :
    g/2*(b-a)^2 ≤ ∫ t in a..b, f t := by
  rw [← risingArea]
  exact intervalIntegral.integral_mono_on hab
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _) hi hl

end GaussianRounds

#print axioms GaussianRounds.risingArea
#print axioms GaussianRounds.fallingArea
#print axioms GaussianRounds.pairedAreas
#print axioms GaussianRounds.risingBound
