import RoundCurvature
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

open Set Filter Topology

theorem excludePeak {f D : ℝ → ℝ} {a b x e : ℝ}
    (hx : x ∈ Ioo a b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (D t) t)
    (he : HasDerivAt D e x) (hp : 0 < e) :
    ¬IsMaxOn f (Icc a b) x := by
  intro hm
  have hz := (hm.isLocalMax (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero (hd x hx)
  have hs : ∀ᶠ t in 𝓝[>] x, 0 < slope D x t := by
    apply (he.tendsto_slope.mono_left ?_).eventually (lt_mem_nhds hp)
    exact nhdsWithin_mono _ (fun t ht => ne_of_gt ht)
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hx.2 (show x < u from hu))
  have hyb := (lt_min_iff.mp hy').1
  have hyu := (lt_min_iff.mp hy').2
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f D hy
    (hf.mono (Icc_subset_Icc hx.1.le hyb.le))
    (fun t h => hd t ⟨hx.1.trans h.1,h.2.trans hyb⟩)
  have hs' : 0 < slope D x t := hs (show t ∈ Ioo x u from ⟨ht.1, ht.2.trans hyu⟩)
  rw [slope_def_field, hz, sub_zero] at hs'
  have hpos : 0 < D t := by simpa using (lt_div_iff₀ (sub_pos.mpr ht.1)).mp hs'
  rw [ht'] at hpos
  have hmax : f y ≤ f x := hm (show y ∈ Icc a b from ⟨(hx.1.trans hy).le,hyb.le⟩)
  have := (lt_div_iff₀ (sub_pos.mpr hy)).mp hpos
  linarith

/-- A contact at both ends of an affine piece forces an interior
maximum of the product, because h has equal endpoint values. -/
theorem forcedPeak {f h d : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (he : h a = h b) (hd : ∀ t ∈ Ioo a b, HasDerivAt h (d t) t)
    (ha : f a ≤ B) (hb : f b ≤ B)
    (hzero : ∀ t ∈ Ioo a b, d t = 0 → f t = B) :
    ∃ x ∈ Ioo a b, IsMaxOn f (Icc a b) x := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf
  obtain ⟨y,hy,hy0⟩ := exists_hasDerivAt_eq_zero hab hh he hd
  have hfy := hzero y hy hy0
  by_cases h : f x ≤ B
  · exact ⟨y,hy,fun z hz => (hm hz).trans (h.trans hfy.ge)⟩
  · have hxa : a ≠ x := by rintro rfl; exact h ha
    have hxb : x ≠ b := by rintro rfl; exact h hb
    exact ⟨x,⟨hx.1.lt_of_ne hxa,hx.2.lt_of_ne hxb⟩,hm⟩

theorem excludeAffineGap {M D E R h : ℝ → ℝ} {a b B m : ℝ} (hab : a < b) (hm : 0 < m)
    (hf : ContinuousOn (fun x => M x*(R x)^2) (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (he : h a = h b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt h (M x-B/(R x)^2) x)
    (ha : M a*(R a)^2 ≤ B) (hb : M b*(R b)^2 ≤ B)
    (hp : ∀ x ∈ Ioo a b, 0 < M x ∧ 0 < R x)
    (hM : ∀ x ∈ Ioo a b, HasDerivAt M (D x) x)
    (hD : ∀ x ∈ Ioo a b, HasDerivAt D (E x) x)
    (hR : ∀ x ∈ Ioo a b, HasDerivAt R (-m) x)
    (hc : ∀ x ∈ Ioo a b, 0 < D x → 3*(D x)^2 < 2*M x*E x) : False := by
  have hzero : ∀ x ∈ Ioo a b, M x-B/(R x)^2 = 0 → M x*(R x)^2 = B := by
    intro x hx hz
    exact (eq_div_iff (sq_pos_of_pos (hp x hx).2).ne').mp (sub_eq_zero.mp hz)
  obtain ⟨x,hx,hmax⟩ := forcedPeak (d := fun y => M y-B/(R y)^2)
    hab hf hh he hd ha hb hzero
  have hfirst := fun y hy => movingDeriv (hM y hy) (hR y hy)
  have hz := (hmax.isLocalMax (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero (hfirst x hx)
  obtain ⟨hprod,hpos⟩ := criticalSlope (hp x hx).2 hm (hp x hx).1 hz
  have hsecond := movingSecond (hM x hx) (hD x hx) (hR x hx)
  exact excludePeak (D := fun y => D y*(R y)^2-2*m*M y*R y) hx hf hfirst hsecond
    (noFlatPeak (hp x hx).1 (hp x hx).2 hprod (hc x hx hpos)) hmax

end GaussianRounds

#print axioms GaussianRounds.excludePeak
#print axioms GaussianRounds.forcedPeak
#print axioms GaussianRounds.excludeAffineGap
