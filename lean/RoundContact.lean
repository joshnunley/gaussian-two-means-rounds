import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

theorem contactAt {R M u d : ℝ} (hR : 0 < R) (hd : d = M-u^2/R^2) (hd' : d ≤ 0) :
    M*R^2 ≤ u^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hR)).mp
  linarith

theorem predictionDensity {R M u : ℝ} (hR : 0 < R) (h : M*R^2 = u^2) :
    R*M = u^2/R := by
  rw [eq_div_iff hR.ne']
  linarith

theorem priceDensity {R M u γ : ℝ} (hR : 0 < R) (h : M*R^2 = u^2) :
    γ*M = u^2*(γ/R^2) := by
  field_simp
  linear_combination γ*h

theorem terminalLower {j₀ j u R R₀ : ℝ} (hR : 0 < R)
    (hj : 0 ≤ j) (hc : j = j₀ - u^2*(1/R-1/R₀)) :
    u^2 ≤ (j₀ + u^2/R₀)*R := by
  rw [← div_le_iff₀ hR]
  simp only [div_eq_mul_inv] at hc ⊢
  linarith

theorem edgeIdentity {A j u c I : ℝ} (h : j = u^2*(1/c-I))
    (hA : A = j + u^2*I) : A = u^2/c := by
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem initialPrice {A R u c : ℝ} (hp : 0 < A) (hr : 0 < R)
    (h : u/R = u^2*(1/c-1/R)) (ha : A = u^2/c) :
    R = u*(1+u)/A := by
  have eq : (u+u^2)/R = A := by
    simp only [div_eq_mul_inv] at h ha ⊢
    linarith
  rw [div_eq_iff hr.ne'] at eq
  rw [eq_div_iff hp.ne']
  linarith

theorem gapAtShift (x c : ℝ) (hc : 0 ≤ c) :
    |if x ≥ 0 then x+c else x-c| = |x| + c := by
  split
  next h => rw [abs_of_nonneg (add_nonneg h hc), abs_of_nonneg h]
  next h =>
    rw [abs_of_neg (by linarith : x-c < 0), abs_of_neg (by linarith : x < 0)]
    ring

end GaussianRounds

#print axioms GaussianRounds.contactAt
#print axioms GaussianRounds.predictionDensity
#print axioms GaussianRounds.priceDensity
#print axioms GaussianRounds.terminalLower
#print axioms GaussianRounds.edgeIdentity
#print axioms GaussianRounds.initialPrice
#print axioms GaussianRounds.gapAtShift
