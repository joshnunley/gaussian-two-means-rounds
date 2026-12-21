import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

theorem splitStep {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    d - √d * √e = ((d-e)+(√d-√e)^2)/2 := by
  linarith only [Real.sq_sqrt hd, Real.sq_sqrt he]

theorem scheduleCost (n : ℕ) (d k : ℕ → ℝ) (u : ℝ) (hd : ∀ i, 0 ≤ d i) :
    u^2*(∑ i ∈ range n, k i*(d i - √(d i)*√(d (i+1)))) =
    u^2/2*(∑ i ∈ range n, k i*(d i-d (i+1)))+
    u^2/2*(∑ i ∈ range n, k i*(√(d i)-√(d (i+1)))^2) := by
  rw [← mul_add, ← sum_add_distrib, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [splitStep (hd i) (hd (i+1))]
  ring

theorem adjacentNorms {E : Type*} [NormedAddCommGroup E] (x y : E) {d e : ℝ}
    (hx : d = ‖x‖^2) (hy : e = ‖y‖^2) :
    |√d-√e| ≤ ‖x-y‖ := by
  rw [hx,hy,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact abs_norm_sub_norm_le x y

theorem taperBound (n : ℕ) (d k : ℕ → ℝ) (K C : ℝ)
    (hn : 0 < (n : ℝ)) (hk : ∀ i < n, k i ≤ K)
    (hK : 0 ≤ K)
    (ht : ∀ i < n, (√(d i)-√(d (i+1)))^2 ≤ C/(n:ℝ)^3) :
    ∑ i ∈ range n, k i*(√(d i)-√(d (i+1)))^2 ≤ K*C/(n:ℝ)^2 := by
  calc
    _ ≤ ∑ _i ∈ range n, K*(C/(n:ℝ)^3) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul (hk i (mem_range.mp hi)) (ht i (mem_range.mp hi)) (sq_nonneg _) hK
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

theorem densityBound (f g : ℝ) (hf : 0 < f) (c : ℝ) :
    2*c*g-c^2*f ≤ g^2/f := by
  rw [le_div_iff₀ hf]
  nlinarith [sq_nonneg (g-c*f)]

end GaussianRounds

#print axioms GaussianRounds.splitStep
#print axioms GaussianRounds.scheduleCost
#print axioms GaussianRounds.adjacentNorms
#print axioms GaussianRounds.taperBound
#print axioms GaussianRounds.densityBound
