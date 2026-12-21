import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem massDiff (x y : E) :
    |‖x‖^2 - ‖y‖^2| ≤ ‖x-y‖ * ‖x+y‖ := by
  have h : inner ℝ (x-y) (x+y) = ‖x‖^2 - ‖y‖^2 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm y x,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [← h]
  exact abs_real_inner_le_norm _ _

theorem massVariation (n : ℕ) (x y : ℕ → E) {e : ℝ} (he : 0 ≤ e)
    (hx : ∑ i ∈ range n, ‖x i‖^2 = 1) (hy : ∑ i ∈ range n, ‖y i‖^2 = 1)
    (hd : ∑ i ∈ range n, ‖x i-y i‖^2 ≤ e^2) :
    ∑ i ∈ range n, |‖x i‖^2-‖y i‖^2| ≤ 2*e := by
  have hp : ∑ i ∈ range n, ‖x i+y i‖^2 ≤ 4 := by
    calc
      _ ≤ ∑ i ∈ range n, (2*‖x i‖^2 + 2*‖y i‖^2) := by
        apply sum_le_sum
        intro i _
        have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x i) (y i)) 2
        nlinarith [sq_nonneg (‖x i‖-‖y i‖)]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx,hy]; norm_num
  refine (sum_le_sum fun i _ => massDiff (x i) (y i)).trans ?_
  have hcs := sum_mul_sq_le_sq_mul_sq (range n) (fun i => ‖x i-y i‖) (fun i => ‖x i+y i‖)
  have h := hcs.trans (mul_le_mul hd hp (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  nlinarith

theorem trimmedError (I : Finset ℕ) (g f : ℕ → ℝ) (D e : ℝ)
    (h : ∀ i ∈ I, |f i| ≤ D) (hD : 0 ≤ D) (he : ∑ i ∈ I, |g i| ≤ e) :
    |∑ i ∈ I, f i*g i| ≤ D*e := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left he hD)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

end GaussianRounds

#print axioms GaussianRounds.massDiff
#print axioms GaussianRounds.massVariation
#print axioms GaussianRounds.trimmedError
