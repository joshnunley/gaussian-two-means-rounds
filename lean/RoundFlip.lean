import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem binaryFlip (y x : E) (s : ℝ) (hs : s^2=1)
    (h : ‖y - (2*s) • x‖ ≤ ‖y‖) : ‖x‖^2 ≤ s*inner ℝ y x := by
  have hw := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, mul_pow, hs] at hw
  linarith

theorem movedNorm (q x : E) (s N a h : ℝ) (hq : ‖q‖ = 1) (hs : s^2=1) :
    ‖(N*a*h) • q - (2*s) • x‖^2 =
    N^2*a^2*h^2-4*s*N*a*h*inner ℝ q x+4*‖x‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_left, norm_smul, hq,
    mul_one, Real.norm_eq_abs, sq_abs, norm_smul, Real.norm_eq_abs, mul_pow |2*s| ‖x‖, sq_abs, mul_pow 2 s, hs]
  ring

theorem movedMargin (q x : E) {s N a h m : ℝ} (hq : ‖q‖ = 1) (hs : s^2=1)
    (ha : a^2=1-m^2)
    (hopt : ‖(N*a*h) • q - (2*s) • x‖^2 ≤ (N^2-(N*m-2*s)^2)*h^2) :
    ‖x‖^2+h^2 ≤ s*N*h*(a*inner ℝ q x+m*h) := by
  rw [movedNorm _ _ _ _ _ _ hq hs] at hopt
  linarith only [hopt, congrArg (fun r : ℝ => N^2*r*h^2) ha,
    congrArg (fun r : ℝ => r*h^2) hs]

theorem marginNormalize {s N h a m y L : ℝ} (hN : 0 < N) (hh : 0 < h) (ha : 0 < a)
    (hopt : L ≤ s*N*h*(a*y+m*h)) :
    L/(N*a*h) ≤ s*(y+m*h/a) := by
  field_simp
  linarith

end GaussianRounds

#print axioms GaussianRounds.binaryFlip
#print axioms GaussianRounds.movedNorm
#print axioms GaussianRounds.movedMargin
#print axioms GaussianRounds.marginNormalize
