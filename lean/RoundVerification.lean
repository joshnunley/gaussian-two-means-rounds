import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

/-- Quadratic plus verification losses before the sign is optimized. -/
theorem combinedResidual {A ε C B H v c T V D D₀ : ℝ}
    (a : 2*A = B+c+2*v)
    (dual : 2*T = 2*H+C+c+V-D)
    (budget : C ≤ B+ε) (res : D₀ ≤ D) :
    D₀ + 2*(v-H-V/2) ≤ 2*(A+ε/2-T) := by linarith

theorem controlIdentity {v x y cost e t z : ℝ}
    (h : v = x-cost/2+e/2) (hz : z = y+cost) (ht : t = v-y-cost/2) :
    t = x-z+e/2 := by linarith

theorem wrongSignCost {s x δ : ℝ} (hs : s = 1 ∨ s = -1)
    (hw : s*x ≤ 0) (hx : δ ≤ |x|) : 2*δ ≤ |x|-s*x := by
  rcases hs with rfl|rfl
  · rw [abs_of_nonpos (by linarith : x ≤ 0)] at hx ⊢
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ x)] at hx ⊢
    linarith

theorem weightedGap {C B U D T H A k E ε : ℝ}
    (h : 2*(T-H) = C+U-D) (hb : C ≤ B+ε)
    (ha : B + 2*H + U ≤ 2*A) (hd : k*E ≤ D) :
    k*E ≤ 2*(A-T)+ε := by linarith

end GaussianRounds

#print axioms GaussianRounds.combinedResidual
#print axioms GaussianRounds.controlIdentity
#print axioms GaussianRounds.wrongSignCost
#print axioms GaussianRounds.weightedGap
