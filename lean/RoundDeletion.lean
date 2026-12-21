import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

theorem prefixCharge {k₀ kτ e I : ℝ} (h : I ≤ (kτ-k₀)*e) :
    k₀*e + I ≤ kτ*e := by linarith

theorem retainedCost {t U C D u ε : ℝ} (ht : t < 1)
    (pre : U ≤ (1-t)*C) (suffix : C ≤ u^2*(D/(1-t))+ε) :
    U ≤ u^2*D+(1-t)*ε := by
  have h := mul_le_mul_of_nonneg_left suffix (sub_nonneg.mpr ht.le)
  apply pre.trans
  apply h.trans
  have h0 : 0 < 1-t := by linarith
  field_simp
  linarith

theorem deletionGap {A u F I C ε P T : ℝ}
    (budget : C ≤ u^2*(F-I)+ε)
    (sign : 2*T ≤ C+P) (price : u^2*F+P ≤ 2*A) :
    T ≤ A-u^2/2*I+ε/2 := by linarith

theorem excludeLargeProjection {A u k e r τ I ε T : ℝ}
    (hk : 0 < k) (he : 0 < e)
    (ht : τ = r^2) (hi : τ*k ≤ I)
    (gap : T ≤ A-u^2/2*I+ε/2) (near : A-ε ≤ T)
    (small : 3*ε < u^2*(e^2*k)) : r < e := by
  by_contra! h
  have h0 : e^2 ≤ r^2 := by nlinarith
  rw [ht] at hi
  have hi' := (mul_le_mul_of_nonneg_right h0 hk.le).trans hi
  linarith only [small, gap, near, mul_le_mul_of_nonneg_left hi' (sq_nonneg u)]

theorem rowMass {r K b e : ℝ} (hk : 0 ≤ K) (he : r ≤ e)
    (hb : |b| ≤ K*r) : b^2 ≤ K^2*e^2 := by
  rw [← mul_pow, ← sq_abs b]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans (mul_le_mul_of_nonneg_left he hk)) 2

theorem tailCount (n : ℕ) (I : Finset ℕ) (x : ℕ → ℝ) (T K : ℝ)
    (h : ∀ i ∈ I, T ≤ (x i)^2)
    (hb : ∑ i ∈ I, (x i)^2 ≤ n*K) : I.card*T ≤ n*K := by
  have hs : ∑ _i ∈ I, T ≤ ∑ i ∈ I, (x i)^2 := sum_le_sum h
  simpa only [sum_const, nsmul_eq_mul] using hs.trans hb

end GaussianRounds

#print axioms GaussianRounds.prefixCharge
#print axioms GaussianRounds.retainedCost
#print axioms GaussianRounds.deletionGap
#print axioms GaussianRounds.excludeLargeProjection
#print axioms GaussianRounds.rowMass
#print axioms GaussianRounds.tailCount
