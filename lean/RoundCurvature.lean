import RoundBase
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

theorem covarianceGain {D k C W k' : ℝ} (hk : 0 ≤ k) (hD : k ≤ D)
    (hC : 0 < C) (hW : 0 ≤ W) (he : k' = C+W+k*D) : k^2 < k' := by
  linarith only [he, hC, hW, mul_le_mul_of_nonneg_left hD hk]

theorem logSlope {M D : ℝ → ℝ} {x M₂ : ℝ}
    (hd : HasDerivAt M (D x) x) (hdd : HasDerivAt D M₂ x)
    (hp : 0 < M x) :
    HasDerivAt (fun t => D t / (2 * M t))
      ((M x * M₂ - (D x)^2)/(2 * (M x)^2)) x := by
  have hdv := HasDerivAt.div hdd (hd.const_mul 2) (by dsimp; positivity)
  convert hdv using 1 <;> first | rfl | field_simp

theorem curvature {M D D₂ : ℝ} (hM : 0 < M)
    (h : (D/(2*M))^2 < (M*D₂-D^2)/(2*M^2)) :
    3*D^2 < 2*M*D₂ := by
  field_simp at h
  linarith

theorem movingDeriv {M R : ℝ → ℝ} {x d m : ℝ}
    (h : HasDerivAt M d x) (hR : HasDerivAt R (-m) x) :
    HasDerivAt (fun t => M t * (R t)^2) (d * (R x)^2 - 2*m*M x * R x) x := by
  have hq := HasDerivAt.mul h (hR.pow 2)
  convert hq using 1 <;> first | rfl | (simp only [Pi.pow_apply]; ring)

theorem movingSecond {M D R : ℝ → ℝ} {x m e : ℝ}
    (h : HasDerivAt M (D x) x) (hd : HasDerivAt D e x)
    (hR : HasDerivAt R (-m) x) :
    HasDerivAt (fun t => D t * (R t)^2 - 2*m*M t * R t)
      (e*(R x)^2 - 4*m*D x*R x + 2*m^2*M x) x := by
  have hq := HasDerivAt.sub (HasDerivAt.mul hd (hR.pow 2)) (HasDerivAt.mul (h.const_mul (2*m)) hR)
  convert hq using 1 <;> first | rfl | (simp only [Pi.pow_apply]; ring)

theorem criticalSlope {d M R m : ℝ} (hR : 0 < R) (hm : 0 < m) (hM : 0 < M)
    (h : d*R^2-2*m*M*R = 0) : d*R = 2*m*M ∧ 0 < d := by
  have he : d*R = 2*m*M := by
    apply mul_right_cancel₀ hR.ne'
    linarith
  exact ⟨he, pos_of_mul_pos_left (he.symm ▸ (by positivity : 0 < 2*m*M)) hR.le⟩

theorem noFlatPeak {d e M R m : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hd : d*R = 2*m*M) (hc : 3*d^2 < 2*M*e) :
    0 < e*R^2 - 4*m*d*R + 2*m^2*M := by
  apply pos_of_mul_pos_right _ hM.le
  have hs := mul_lt_mul_of_pos_right hc (sq_pos_of_pos hR)
  have ht := congrArg (fun t : ℝ => t^2) hd
  linarith only [hs, ht, congrArg (fun t : ℝ => t*(m*M)) hd]

end GaussianRounds

#print axioms GaussianRounds.covarianceGain
#print axioms GaussianRounds.logSlope
#print axioms GaussianRounds.curvature
#print axioms GaussianRounds.movingDeriv
#print axioms GaussianRounds.movingSecond
#print axioms GaussianRounds.criticalSlope
#print axioms GaussianRounds.noFlatPeak
