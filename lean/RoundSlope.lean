import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

/-- Pointwise remainder in the normalized covariance identity. -/
def remTerm (c z J d τ : ℝ) := 2*d*(τ-c*z) + z*J*(6*c*z-5*τ)

theorem remExpansion (c z J d τ : ℝ) :
    τ*(2*d-5*z*J) + 2*c*z*(3*z*J-d) = remTerm c z J d τ := by
  unfold remTerm
  ring

theorem remLower {c z J d τ : ℝ} (hτ : τ ≤ c*z) (hd : d ≤ 3*z*J) :
    z*J*τ ≤ remTerm c z J d τ := by
  unfold remTerm
  linarith only [mul_nonneg (sub_nonneg.mpr hτ) (sub_nonneg.mpr hd)]

theorem remNonneg {c z J d τ : ℝ} (hz : 0 ≤ z) (hJ : 0 ≤ J) (hp : 0 ≤ τ)
    (hτ : τ ≤ c*z) (hd : d ≤ 3*z*J) : 0 ≤ remTerm c z J d τ :=
  le_trans (mul_nonneg (mul_nonneg hz hJ) hp) (remLower hτ hd)

theorem slopeDrops {m c z J N d r : ℝ} (hm : 0 < m) (hz : 0 < z)
    (hJ : 0 ≤ J) (hN : 0 ≤ N) (hr : 0 ≤ r) (hd : c*d ≤ 3*z*J) :
    (-2*z)*J+c*d-((m+J)*(N+z)+z*(r+J+(m+J))) < 0 := by
  linarith only [hd, mul_pos hm hz, mul_nonneg hm.le hN, mul_nonneg hJ hN,
    mul_nonneg hz.le hr, mul_nonneg hz.le hJ]

theorem centeredFlux (w c z J N φ k : ℝ) :
    -w*(N+z)*z + w*(c*J-φ) + w*(φ-k) = w*((c*J-z*(N+z))-k) := by ring

theorem ratioBounds {w F c z : ℝ} (hw : 0 < w) (hF : 0 ≤ F)
    (hf : 0 ≤ w*c*z - F) : 0 ≤ F/w ∧ F/w ≤ c*z := by
  exact ⟨div_nonneg hF hw.le, (div_le_iff₀ hw).mpr (by linarith)⟩

theorem centeredCancellation (φ k D H P G : ℝ) :
    D*φ + G + (φ-k)*(H+P-D) = (φ-k)*H + ((φ-k)*P + G) + k*D := by ring

end GaussianRounds

#print axioms GaussianRounds.remExpansion
#print axioms GaussianRounds.remLower
#print axioms GaussianRounds.remNonneg
#print axioms GaussianRounds.slopeDrops
#print axioms GaussianRounds.centeredFlux
#print axioms GaussianRounds.ratioBounds
#print axioms GaussianRounds.centeredCancellation
