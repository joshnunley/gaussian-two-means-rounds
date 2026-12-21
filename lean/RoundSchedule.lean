import RoundShift
import RoundTaper

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- d i = Δ_(i+1) with zero appended at n. -/
def delayed (n : ℕ) (d : ℕ → ℝ) (x : ℕ → E) :=
  ∑ i ∈ range n, forwardScale (d i) (d (i+1)) • x i

theorem delayedInner (n : ℕ) (d k : ℕ → ℝ) (x : ℕ → E) (S : E) (u : ℝ)
    (hd : ∀ i < n, 0 < d i) (he : ∀ i, 0 ≤ d i)
    (hx : ∀ i < n, inner ℝ S (x i) = u^2*d i*k i) :
    inner ℝ S (delayed n d x) =
    u^2 * ∑ i ∈ range n, k i * (√(d i) * √(d (i+1))) := by
  unfold delayed
  rw [inner_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [stepCovariance (x i) S (hd i h) (he (i+1)) (hx i h)]
  ring

theorem signedLoss (n : ℕ) (d k : ℕ → ℝ) (x : ℕ → E) (S : E) (u A B : ℝ)
    (hd : ∀ i < n, 0 < d i) (he : ∀ i, 0 ≤ d i)
    (hx : ∀ i < n, inner ℝ S (x i) = u^2*d i*k i)
    (ha : A=B+u^2*(∑ i ∈ range n, k i*d i)) :
    A-(B+inner ℝ S (delayed n d x)) =
    u^2/2*(∑ i ∈ range n, k i*(d i-d (i+1)))+
    u^2/2*(∑ i ∈ range n, k i*(√(d i)-√(d (i+1)))^2) := by
  rw [delayedInner n d k x S u hd he hx, ha, ← scheduleCost n d k u he, add_sub_add_left_eq_sub,
      ← mul_sub, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem delayedBudget (n : ℕ) (d t : ℕ → ℝ) (x : ℕ → E) (u : ℝ)
    (hd : ∀ i < n, 0 < d i) (he : ∀ i, 0 ≤ d i)
    (hl : ∀ i < n, d (i+1) = t (i+1)-t i) (ht : t n = 1)
    (hh : ∀ i j, i < j → inner ℝ (x i) (x j) = 0)
    (hx : ∀ i < n, ‖x i‖^2 = u^2*d i) :
    ‖delayed n d x‖^2 = u^2*(1-t 0) := by
  unfold delayed
  apply suffixCost _ n t u _ _ ht
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, hh i j hij, mul_zero, mul_zero]
  · intro i hi
    rw [shiftedMass (x i) (hd i hi) (he (i+1)) (hx i hi), hl i hi]

end GaussianRounds

#print axioms GaussianRounds.delayedInner
#print axioms GaussianRounds.signedLoss
#print axioms GaussianRounds.delayedBudget
