import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

theorem longMass (I : Finset ℕ) (d : ℕ → ℝ) {L m C : ℝ}
    (hl : 0 < L) (hm : 0 < m) (hd : ∀ i ∈ I, L/m ≤ d i)
    (hs : ∑ i ∈ I, (d i)^2 ≤ C/m) :
    ∑ i ∈ I, d i ≤ C/L := by
  have h : L/m * ∑ i ∈ I, d i ≤ C/m := by
    rw [mul_sum]
    apply le_trans _ hs
    apply sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hd i hi) ((div_nonneg hl.le hm.le).trans (hd i hi))
  field_simp at h ⊢
  linarith

theorem keptSquares (I : Finset ℕ) (d k : ℕ → ℝ) (m : ℕ)
    (hc : I.card ≤ m+1) (hk : ∀ i ∈ I, 0 ≤ k i) :
    (∑ i ∈ I, √(k i)*d i)^2 ≤ ((m:ℝ)+1) * ∑ i ∈ I, k i*(d i)^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun i => √(k i)*d i)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
  apply hh.trans
  have he : ∑ i ∈ I, (√(k i)*d i)^2 = ∑ i ∈ I, k i*(d i)^2 := by
    exact sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hk i hi)]
  rw [he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (sum_nonneg fun i hi => mul_nonneg (hk i hi) (sq_nonneg _))

theorem localError (I : Finset ℕ) (d g : ℕ → ℝ) (B V : ℝ)
    (hg : ∀ i ∈ I, 0 ≤ g i) (hd : ∀ i ∈ I, |d i| ≤ B)
    (ht : ∑ i ∈ I, g i ≤ V) : ∑ i ∈ I, (d i)^2*g i ≤ B^2*V := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg B))
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i hi) 2) (hg i hi)

end GaussianRounds

#print axioms GaussianRounds.longMass
#print axioms GaussianRounds.keptSquares
#print axioms GaussianRounds.localError
