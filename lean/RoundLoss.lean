import RoundTail

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Charge the grid sign at every right endpoint, including the last.
The displacement has zero final increment. -/
theorem twoLosses (n : ℕ) (U T : ℕ → E) (k R : ℕ → ℝ)
    (A u B I D W Z e : ℝ)
    (hk : Monotone k) (hp : 0 ≤ k 0) (hr : ∀ i, k i*R i=1)
    (hu : charge (n+1) k U ≤ u^2*D)
    (ht : charge (n+1) R T + e = W)
    (ha : 2*B + u^2*I + W + 2*Z ≤ 2*A) :
    u^2*(I-D)+e+2*Z ≤
      2*(A-(B+ ∑ i ∈ range (n+1), inner ℝ (U i) (T i))) := by
  have h := dualBound (n+1) k R U T hr (fun i => hk (Nat.zero_le i))
  have he : 0 ≤ k 0*(∑ i ∈ range (n+1), ‖U i - R i • T i‖^2) :=
    mul_nonneg hp (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [hu,ht,ha,h,he]

theorem initialCorrection (g z a : ℝ) :
    (g-z^2)/a^2 = g/a^2-(z/a)^2 := by
  rw [div_pow, sub_div]

theorem standardizedChange (g h z a : ℝ) :
    (g-z^2)/a^2 - (h-z^2)/a^2 = (g-h)/a^2 := by ring

theorem relaxSign {z a e : ℝ} (ha : 0 < a) (he : 0 ≤ e)
    (hz : a^2 = 1-z^2) : e ≤ e/a^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ha)]
  exact mul_le_of_le_one_right he (by linarith [sq_nonneg z])

theorem twoHalves {A T X Y u q e : ℝ}
    (h : X+Y ≤ 2*(A-T)) (hx : u^2/2*q-e ≤ X) (hy : u^2/2*q-e ≤ Y) :
    u^2/2*q-e ≤ A-T := by linarith

end GaussianRounds

#print axioms GaussianRounds.twoLosses
#print axioms GaussianRounds.initialCorrection
#print axioms GaussianRounds.standardizedChange
#print axioms GaussianRounds.relaxSign
#print axioms GaussianRounds.twoHalves
