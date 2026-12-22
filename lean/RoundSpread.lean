import RoundWalk
import RoundTilt
import Mathlib.MeasureTheory.Integral.Layercake

/-! A path steered by increasing feedback is at least as spread out as the walk itself. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

/-- Indicator of the centered interval of half-length `h`. -/
def box (h : ℝ) (x : ℝ) : ℝ := (Icc (-h) h).indicator 1 x

lemma box_mild (h : ℝ) : Mild (box h) := by
  refine .bdd (measurable_one.indicator measurableSet_Icc) (A := 1) fun x => ?_
  unfold box
  by_cases hx : x ∈ Icc (-h) h <;> simp [hx]

lemma box_iff {h x : ℝ} : x ∈ Icc (-h) h ↔ |x| ≤ h := by rw [mem_Icc, abs_le]

lemma box_even (h x : ℝ) : box h (-x) = box h x := by
  unfold box
  by_cases hx : |x| ≤ h
  · rw [indicator_of_mem (box_iff.2 hx), indicator_of_mem (box_iff.2 (by rwa [abs_neg]))]; rfl
  · rw [indicator_of_notMem (mt box_iff.1 hx),
      indicator_of_notMem (mt box_iff.1 (by rwa [abs_neg]))]

lemma heat_even {F : ℝ → ℝ} {d : ℝ≥0} (hF : ∀ x, F (-x) = F x) (x : ℝ) :
    heat d F (-x) = heat d F x := by
  have := back_even (l := 0) (d := d) hF x
  simpa [back] using this

/-- Smoothing an interval leaves a function decreasing in the distance from its center. -/
lemma heat_box (h : ℝ) {d : ℝ≥0} (hd : d ≠ 0) : AntitoneOn (heat d (box h)) (Ici 0) := by
  have hm := box_mild h
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (heat_cont hd hm).continuousOn
    (fun x _ => (heat_deriv hd hm x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(heat_deriv hd hm x).deriv]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have i1 := (hm.mul Mild.id).int_shift d x
  have i2 := (hm.int_shift d x).const_mul x
  have i3 : Integrable (fun z => box h (x + z) * z) (gau d) := by
    refine (i1.sub i2).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; ring
  have e1 : heat d (fun y => box h y * y) x - x * heat d (box h) x =
      ∫ z, box h (x + z) * z ∂(gau d) := by
    rw [heat, heat, ← integral_const_mul, ← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  have hn : (gau d).map (fun z => -z) = gau d := by simp [gau, gaussianReal_map_neg]
  have e2 : ∫ z, box h (x + z) * z ∂(gau d) = ∫ z, box h (x + -z) * -z ∂(gau d) := by
    have := (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := gau d)
      (fun z => box h (x + z) * z)
    change ∫ z, box h (x + z) * z ∂((gau d).map fun z => -z) = _ at this
    rw [hn] at this
    exact this
  have i4 : Integrable (fun z => box h (x + -z) * -z) (gau d) := by
    have := (MeasurableEquiv.neg ℝ).measurableEmbedding.integrable_map_iff (μ := gau d)
      (g := fun z => box h (x + z) * z)
    change Integrable _ ((gau d).map fun z => -z) ↔ _ at this
    rw [hn] at this
    exact this.1 i3
  have e3 : 2 * ∫ z, box h (x + z) * z ∂(gau d) =
      ∫ z, (box h (x + z) * z + box h (x + -z) * -z) ∂(gau d) := by
    rw [integral_add i3 i4, ← e2]; ring
  have e4 : ∫ z, (box h (x + z) * z + box h (x + -z) * -z) ∂(gau d) ≤ 0 := by
    refine integral_nonpos fun z => ?_
    have k : ∀ a b : ℝ, |a| ≤ |b| → box h b ≤ box h a := fun a b hab => by
      unfold box
      by_cases hb : |b| ≤ h
      · rw [indicator_of_mem (box_iff.2 hb), indicator_of_mem (box_iff.2 (hab.trans hb))]; rfl
      · rw [indicator_of_notMem (mt box_iff.1 hb)]
        exact indicator_nonneg (by simp) _
    simp only [Pi.zero_apply]
    rcases le_total 0 z with hz | hz
    · have := k (x + -z) (x + z) (by
        rw [abs_of_nonneg (by linarith : 0 ≤ x + z)]; exact abs_le.2 ⟨by linarith, by linarith⟩)
      nlinarith
    · have := k (x + z) (x + -z) (by
        rw [abs_of_nonneg (by linarith : 0 ≤ x + -z)]; exact abs_le.2 ⟨by linarith, by linarith⟩)
      nlinarith
  rw [e1]; linarith

/-- Intervals are no more likely than centered intervals for the Gaussian law of variance `t`. -/
def Spread {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ) (t : ℝ≥0) : Prop :=
  ∀ m h : ℝ, μ.real {ω | |Z ω - m| ≤ h} ≤ (gau t).real {x | |x| ≤ h}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An expanding map keeps the spread. -/
lemma Spread.expand {Z : Ω → ℝ} {t : ℝ≥0} (h : Spread μ Z t) {T : ℝ → ℝ}
    (hT : ∀ x y, x ≤ y → y - x ≤ T y - T x) : Spread μ (fun ω => T (Z ω)) t := by
  intro m r
  rcases (({x | |T x - m| ≤ r} : Set ℝ)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · have : {ω | |T (Z ω) - m| ≤ r} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hω
      have : Z ω ∈ ({x | |T x - m| ≤ r} : Set ℝ) := hω
      rw [he] at this; exact this
    rw [this]; simp
  · have key : ∀ x ∈ ({x | |T x - m| ≤ r} : Set ℝ), ∀ y ∈ ({x | |T x - m| ≤ r} : Set ℝ),
        y ≤ x + 2 * r := fun x hx y hy => by
      have hx' := abs_le.1 (show |T x - m| ≤ r from hx)
      have hy' := abs_le.1 (show |T y - m| ≤ r from hy)
      rcases le_total x y with hxy | hxy
      · linarith [hT x y hxy]
      · linarith
    have hb : BddBelow ({x | |T x - m| ≤ r} : Set ℝ) :=
      ⟨x0 - 2 * r, fun y hy => by linarith [key y hy x0 hx0]⟩
    set a := sInf ({x | |T x - m| ≤ r} : Set ℝ)
    refine le_trans (measureReal_mono fun ω hω => ?_) (h (a + r) r)
    have hω' : Z ω ∈ ({x | |T x - m| ≤ r} : Set ℝ) := hω
    have h1 : a ≤ Z ω := csInf_le hb hω'
    have h2 : Z ω - 2 * r ≤ a := le_csInf ⟨x0, hx0⟩ fun y hy => by linarith [key y hy _ hω']
    change |Z ω - (a + r)| ≤ r
    rw [abs_le]; constructor <;> linarith

lemma cut {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (F : α → ℝ)
    (hF : ∀ a, F a ≤ 1) : IntegrableOn (fun s => ν.real {a | s ≤ F a}) (Ioi 0) := by
  have hanti : Antitone fun s : ℝ => ν.real {a | s ≤ F a} := fun s s' hs =>
    measureReal_mono fun a (ha : s' ≤ F a) => hs.trans ha
  have : IntegrableOn (fun s => ν.real {a | s ≤ F a}) (Ioc 0 1) :=
    Measure.integrableOn_of_bounded (M := 1) (by simp) hanti.measurable.aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine this.of_forall_sdiff_eq_zero measurableSet_Ioi fun s hs => ?_
  have hs1 : 1 < s := by
    by_contra hc; exact hs.2 ⟨hs.1, not_lt.1 hc⟩
  have : {a | s ≤ F a} = ∅ := by
    ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact (hF a).trans_lt hs1
  rw [this]; simp

section noise
variable {Ω : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Fresh Gaussian noise adds its variance to the spread. -/
lemma Spread.noise (hG : G ≤ mΩ) {Z g : Ω → ℝ} (hZ : Measurable[G] Z)
    (hg : Measurable g) (hi : Indep (MeasurableSpace.comap g inferInstance) G μ) {t d : ℝ≥0}
    (hd : d ≠ 0) (hl : μ.map g = gau d) (h : Spread μ Z t) :
    Spread μ (fun ω => Z ω + g ω) (t + d) := by
  intro m r
  have hZ' := hZ.mono hG le_rfl
  set φ := heat d (box r)
  have hφm : Continuous φ := heat_cont hd (box_mild r)
  have hb : ∀ x, 0 ≤ box r x ∧ box r x ≤ 1 := fun x => by
    unfold box; by_cases hx : x ∈ Icc (-r) r <;> simp [hx]
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => integral_nonneg fun z => (hb _).1
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => by
    have := heat_mono (d := d) (box_mild r) (Mild.const 1) (fun x => (hb x).2) x
    rwa [heat_const] at this
  have e1 : μ.real {ω | |Z ω + g ω - m| ≤ r} = ∫ ω, φ (Z ω - m) ∂μ := by
    have mbox := (box_mild r).1
    have i : Integrable (fun ω => box r (Z ω - m + g ω)) μ :=
      Integrable.of_bound (mbox.comp (by fun_prop)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]; exact (hb _).2)
    have := (fresh hG (hZ.sub_const m) hg hi hl (Ψ := fun p : ℝ × ℝ => box r (p.1 + p.2))
      (mbox.comp (by fun_prop)) i).1
    simp only at this
    have e : ∫ ω, φ (Z ω - m) ∂μ = ∫ ω, box r (Z ω - m + g ω) ∂μ := this.symm
    have ms : MeasurableSet {ω | |Z ω + g ω - m| ≤ r} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [e, ← integral_indicator_one ms]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have e' : Z ω + g ω - m = Z ω - m + g ω := by ring
    change _ = box r (Z ω - m + g ω)
    by_cases hω : |Z ω + g ω - m| ≤ r
    · have h1 : ω ∈ {ω | |Z ω + g ω - m| ≤ r} := hω
      rw [indicator_of_mem h1, box, indicator_of_mem (box_iff.2 (e' ▸ hω))]; rfl
    · have h1 : ω ∉ {ω | |Z ω + g ω - m| ≤ r} := hω
      rw [indicator_of_notMem h1, box, indicator_of_notMem (mt box_iff.1 (e' ▸ hω))]
  have e2 : (gau (t + d)).real {x | |x| ≤ r} = ∫ x, φ x ∂(gau t) := by
    have hc : (gau t).conv (gau d) = gau (t + d) := by
      simpa using gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := t) (v₂ := d)
    have ms : MeasurableSet {x : ℝ | |x| ≤ r} := measurableSet_le (by fun_prop) measurable_const
    rw [← integral_indicator_one ms, ← hc, integral_conv]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [box]
      congr 1; ext y; exact box_iff.symm
    · exact (integrable_const (1 : ℝ)).indicator ms
  have i1 : Integrable (fun ω => φ (Z ω - m)) μ :=
    Integrable.of_bound (hφm.measurable.comp (hZ'.sub_const m)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 _)]; exact hφ1 _)
  have i2 : Integrable φ (gau t) :=
    Integrable.of_bound hφm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 _)]; exact hφ1 _)
  have hev : ∀ x, φ |x| = φ x := fun x => by
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    exact heat_even (box_even r) x
  have key : ∀ s, μ.real {ω | s ≤ φ (Z ω - m)} ≤ (gau t).real {x | s ≤ φ x} := by
    intro s
    by_cases hall : ∀ x, s ≤ φ x
    · have : {x : ℝ | s ≤ φ x} = univ := eq_univ_of_forall hall
      rw [this, probReal_univ]; exact measureReal_le_one
    push Not at hall
    obtain ⟨x1, hx1⟩ := hall
    by_cases hne : ({x | 0 ≤ x ∧ s ≤ φ x} : Set ℝ).Nonempty
    · have hbd : BddAbove ({x | 0 ≤ x ∧ s ≤ φ x} : Set ℝ) := ⟨|x1|, fun x hx => by
        by_contra hc
        have := heat_box r hd (abs_nonneg x1) hx.1 (not_le.1 hc).le
        have h3 : φ x ≤ φ |x1| := this
        rw [hev] at h3
        linarith [hx.2]⟩
      have hcl : IsClosed ({x | 0 ≤ x ∧ s ≤ φ x} : Set ℝ) :=
        (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hφm)
      have hmem := hcl.csSup_mem hne hbd
      set ρ := sSup ({x | 0 ≤ x ∧ s ≤ φ x} : Set ℝ)
      have hiff : ∀ x, s ≤ φ x ↔ |x| ≤ ρ := fun x => by
        constructor
        · intro hx; exact le_csSup hbd ⟨abs_nonneg _, by rwa [hev]⟩
        · intro hx
          have h3 : φ ρ ≤ φ |x| := heat_box r hd (abs_nonneg x) hmem.1 hx
          rw [hev] at h3
          exact hmem.2.trans h3
      simp only [hiff]
      exact h m ρ
    · have : {ω | s ≤ φ (Z ω - m)} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hω => hne ⟨|Z ω - m|, abs_nonneg _, by rwa [hev]⟩
      rw [this]; simp
  rw [e1, e2, i1.integral_eq_integral_meas_le (Eventually.of_forall fun ω => hφ0 _),
    i2.integral_eq_integral_meas_le (Eventually.of_forall hφ0)]
  exact integral_mono (cut μ _ fun ω => hφ1 _) (cut (gau t) _ hφ1) key

end noise

/-- Centered intervals under the standard Gaussian law. -/
lemma gau_box {h : ℝ} (hh : 0 ≤ h) : (gau 1).real {x | |x| ≤ h} ≤ h := by
  have e : {x : ℝ | |x| ≤ h} = Icc (-h) h := by ext x; exact box_iff.symm
  have ms : MeasurableSet (Icc (-h) h) := measurableSet_Icc
  rw [e, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  have b : ∀ x, gaussianPDFReal 0 1 x ≤ 1 / 2 := fun x => by
    rw [gaussianPDFReal]
    have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        rw [neg_div]; exact neg_nonpos.2 (by positivity))
    have h2 : (2 : ℝ) ≤ √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      simp only [NNReal.coe_one]; nlinarith [Real.two_le_pi]
    calc _ ≤ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one, one_div]; exact inv_anti₀ (by norm_num) h2
  calc _ ≤ ∫ _ in Icc (-h) h, (1 / 2 : ℝ) :=
        setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (by simp)) b
    _ = h := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring

end GaussianRounds

#print axioms GaussianRounds.Spread.noise
#print axioms GaussianRounds.gau_box
