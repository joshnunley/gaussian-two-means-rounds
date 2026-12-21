import RoundCenters
import RoundBalance

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- unnormalized group sums divided by n are p•b+v and w•b−v. -/
theorem groupTerms (cp cm b v q : E) {p w t s h r : ℝ}
    (hq : ‖q‖ = 1) (hd : cp-cm = r • q) (hp : p*t = -(w*s)) (hv : inner ℝ q v = p*t*h) :
    (2*inner ℝ cp (p • b+v)-p*‖cp‖^2) + (2*inner ℝ cm (w • b-v)-w*‖cm‖^2)
    = p*(2*inner ℝ cp b - ‖cp‖^2)+w*(2*inner ℝ cm b-‖cm‖^2)
      +2*h*(p*t*inner ℝ cp q+w*s*inner ℝ cm q) := by
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have hv' := congrArg (fun x : E => inner ℝ x v) hd
  have hq' := congrArg (fun x : E => inner ℝ x q) hd
  change inner ℝ (cp-cm) v = inner ℝ (r • q) v at hv'
  change inner ℝ (cp-cm) q = inner ℝ (r • q) q at hq'
  rw [inner_sub_left, real_inner_smul_left, hv] at hv'
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hq] at hq'
  linear_combination 2*hv' - 2*h*p*t*hq' - 2*h*inner ℝ cm q*hp

theorem assignmentGain (cp cm b v q : E) {m a h r : ℝ}
    (hq : ‖q‖ = 1) (ha : 0 < a) (hs : a^2 = 1-m^2)
    (hd : cp-cm = r • q) (hv : inner ℝ q v = a*h/2) :
    let p := (1+m)/2
    let w := (1-m)/2
    let t := (1-m)/a
    let s := (-1-m)/a
    (2*inner ℝ cp (p • b+v)-p*‖cp‖^2) + (2*inner ℝ cm (w • b-v)-w*‖cm‖^2)
    = ‖b‖^2+h^2 - (p*‖cp-b-(t*h) • q‖^2 + w*‖cm-b-(s*h) • q‖^2) := by
  intro p w t s
  have hp : p*t = a/2 := by
    dsimp [p,t]
    field_simp
    linarith
  obtain ⟨hz,ht⟩ := signMoments ha hs
  have he : p*t = -(w*s) := eq_neg_of_add_eq_zero_left hz
  have hu : inner ℝ q v = p*t*h := by rw [hv,hp]; ring
  rw [groupTerms cp cm b v q hq hd he hu, assignedIdentity cp cm b q p w t s h hq
      (by dsimp [p,w]; ring) hz ht]

end GaussianRounds

#print axioms GaussianRounds.groupTerms
#print axioms GaussianRounds.assignmentGain
