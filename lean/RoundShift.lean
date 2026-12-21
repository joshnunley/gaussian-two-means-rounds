import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def forwardScale (d e : ℝ) := √(e/d)

theorem shiftedMass (x : E) {d e u : ℝ} (hd : 0 < d) (he : 0 ≤ e) (hx : ‖x‖^2 = u^2*d) :
    ‖forwardScale d e • x‖^2 = u^2*e := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hx]
  unfold forwardScale
  rw [Real.sq_sqrt (div_nonneg he hd.le)]
  field_simp

theorem geometricStep {d e : ℝ} (hd : 0 < d) (he : 0 ≤ e) :
    forwardScale d e*d = √d * √e := by
  unfold forwardScale
  rw [Real.sqrt_div he]
  apply (div_mul_eq_mul_div _ _ _).trans
  rw [div_eq_iff (Real.sqrt_pos.2 hd).ne']
  linear_combination -√e * Real.sq_sqrt hd.le

theorem stepCovariance (x S : E) {d e u k : ℝ} (hd : 0 < d) (he : 0 ≤ e)
    (hx : inner ℝ S x = u^2*d*k) :
    inner ℝ S (forwardScale d e • x) = u^2*k*(√d * √e) := by
  rw [real_inner_smul_right, hx, ← geometricStep hd he]
  ring

theorem partialNorm (x : ℕ → E) (n : ℕ) (h : ∀ i j, i < j → inner ℝ (x i) (x j) = 0) :
    ‖∑ i ∈ range n, x i‖^2 = ∑ i ∈ range n, ‖x i‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, norm_add_sq_real, ih, sum_inner, sum_range_succ (fun i => ‖x i‖^2)]
    have hh : ∑ i ∈ range n, inner ℝ (x i) (x n) = 0 :=
      sum_eq_zero fun i hi => h i n (mem_range.mp hi)
    rw [hh]
    ring

theorem suffixCost (x : ℕ → E) (n : ℕ) (t : ℕ → ℝ) (u : ℝ)
    (h : ∀ i j, i < j → inner ℝ (x i) (x j) = 0)
    (hm : ∀ i < n, ‖x i‖^2 = u^2*(t (i+1)-t i)) (ht : t n = 1) :
    ‖∑ i ∈ range n, x i‖^2 = u^2*(1-t 0) := by
  rw [partialNorm x n h, ← ht, ← sum_range_sub t n, mul_sum]
  exact sum_congr rfl fun i hi => hm i (mem_range.mp hi)

end GaussianRounds

#print axioms GaussianRounds.shiftedMass
#print axioms GaussianRounds.geometricStep
#print axioms GaussianRounds.stepCovariance
#print axioms GaussianRounds.partialNorm
#print axioms GaussianRounds.suffixCost
