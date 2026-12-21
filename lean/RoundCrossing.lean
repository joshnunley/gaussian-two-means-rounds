import RoundGap
import RoundSlope

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

open Set Filter Topology

/-- The analytic inputs from the normalized slope calculation at one time.
P and W are the two covariance contributions, with the remainder included in W.
D is the mean of cJ. -/
theorem strictCrossing {M F : ℝ → ℝ} {x e P W D : ℝ}
    (hp : 0 < M x) (hf : HasDerivAt M (F x) x) (he : HasDerivAt F e x)
    (h : 0 ≤ F x)
    (hc : HasDerivAt (fun t => F t/(2*M t)) (P+W+F x/(2*M x)*D) x)
    (hP : 0 < P) (hW : 0 ≤ W) (hD : F x/(2*M x) ≤ D) :
    3*(F x)^2 < 2*M x*e := by
  apply curvature hp
  exact covarianceGain (div_nonneg h (by positivity)) hD hP hW ((logSlope hf he hp).unique hc)

/-- Excludes any positive constant slope magnitude between contacts,
directly from the three signed bounds after integration by parts. -/
theorem crossingToContact {M F E R h P W D : ℝ → ℝ} {a b B m : ℝ}
    (hab : a < b) (hm : 0 < m)
    (hf : ContinuousOn (fun x => M x*(R x)^2) (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (he : h a = h b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt h (M x-B/(R x)^2) x)
    (ha : M a*(R a)^2 ≤ B) (hb : M b*(R b)^2 ≤ B)
    (hp : ∀ x ∈ Ioo a b, 0 < M x ∧ 0 < R x)
    (hM : ∀ x ∈ Ioo a b, HasDerivAt M (F x) x)
    (hF : ∀ x ∈ Ioo a b, HasDerivAt F (E x) x)
    (hR : ∀ x ∈ Ioo a b, HasDerivAt R (-m) x)
    (hc : ∀ x ∈ Ioo a b, 0 < F x →
      HasDerivAt (fun t => F t/(2*M t)) (P x+W x+F x/(2*M x)*D x) x)
    (hs : ∀ x ∈ Ioo a b, 0 < F x → 0 < P x ∧ 0 ≤ W x ∧ F x/(2*M x) ≤ D x) : False := by
  apply excludeAffineGap hab hm hf hh he hd ha hb hp hM hF hR
  intro x hx hx'
  obtain ⟨hP,hW,hD⟩ := hs x hx hx'
  exact strictCrossing (hp x hx).1 (hM x hx) (hF x hx) hx'.le (hc x hx hx') hP hW hD

theorem initialGap {M h : ℝ → ℝ} {a b B R : ℝ}
    (hab : a < b) (hr : 0 < R) (hs : StrictMonoOn M (Icc a b))
    (he : h a = h b) (hh : ContinuousOn h (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt h (M x-B/R^2) x)
    (hb : M b*R^2 ≤ B) : False := by
  obtain ⟨x,hx,hz⟩ := exists_hasDerivAt_eq_zero (f' := fun t => M t-B/R^2) hab hh he hd
  have hm := hs (show x ∈ Icc a b from ⟨hx.1.le,hx.2.le⟩) (right_mem_Icc.mpr hab.le) hx.2
  have := (le_div_iff₀ (sq_pos_of_pos hr)).mpr hb
  linarith

end GaussianRounds

#print axioms GaussianRounds.strictCrossing
#print axioms GaussianRounds.crossingToContact
#print axioms GaussianRounds.initialGap
