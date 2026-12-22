import RoundWedge
import Mathlib.MeasureTheory.Integral.Prod

/-! First variation of the total cost at an optimal reciprocal price. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {β β' R g : ℝ → ℝ} {b u : ℝ}

/-- Reciprocal prices with a finite reciprocal integral. -/
structure Rate (R : ℝ → ℝ) : Prop extends Cone R where
  pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < R t
  inv : IntervalIntegrable (fun t => 1 / R t) volume 0 1

/-- Total cost of a reciprocal price. -/
def total (u : ℝ) (R : ℝ → ℝ) : ℝ := u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, 1 / R t) + value R

/-- A reciprocal price of least total cost. -/
def Best (u : ℝ) (R : ℝ → ℝ) : Prop := Rate R ∧ ∀ R', Rate R' → total u R ≤ total u R'

lemma Cone.add (h : Cone β) (h' : Cone β') : Cone fun t => β t + β' t where
  conc := h.conc.add h'.conc
  anti := h.anti.add h'.anti
  cont := h.cont.add h'.cont
  last := add_nonneg h.last h'.last

lemma Cone.smul (h : Cone β) {a : ℝ} (ha : 0 ≤ a) : Cone fun t => a * β t where
  conc := h.conc.smul ha
  anti _ hs _ ht hst := mul_le_mul_of_nonneg_left (h.anti hs ht hst) ha
  cont := continuousOn_const.mul h.cont
  last := mul_nonneg ha h.last

lemma Cone.congr (h : Cone β) (e : ∀ t ∈ Icc (0 : ℝ) 1, β' t = β t) : Cone β' where
  conc := h.conc.congr fun t ht => (e t ht).symm
  anti s hs t ht hst := by rw [e s hs, e t ht]; exact h.anti hs ht hst
  cont := h.cont.congr e
  last := by rw [e 1 (right_mem_Icc.2 zero_le_one)]; exact h.last

lemma value_lip (h' : Cone β') {δ : ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, β t ≤ β' t + δ) :
    value β ≤ value β' + δ / 2 := by
  refine csSup_le ⟨_, 1, one_pos, _, one_sign _, rfl⟩ ?_
  rintro v ⟨N, hN, S, hS, rfl⟩
  have a := Walk.score_le_score (W := canon N (mesh N)) (β := β) (β' := β') (δ := δ) hN hS
    fun k _ => hb _ (node_mem _ _)
  linarith [score_le_value' h' hN hS]

lemma value_congr (h : Cone β) (e : ∀ t ∈ Icc (0 : ℝ) 1, β' t = β t) : value β' = value β := by
  have a := value_lip (β := β') h (δ := 0) fun t ht => by rw [e t ht, add_zero]
  have c := value_lip (β := β) (h.congr e) (δ := 0) fun t ht => by rw [e t ht, add_zero]
  linarith

/-- Change of the value along a segment, bounded by the limiting load. -/
theorem value_var (h : Cone R) (hg : Wedge g) (hb : 0 ≤ b) {σ : ℝ} (hσ : |σ| ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ θ0 > 0, ∀ θ, 0 < θ → θ ≤ θ0 → Cone (fun t => R t + σ * θ * tail b g t) →
      value (fun t => R t + σ * θ * tail b g t) ≤
        value R + σ * θ / 2 * (b + ∫ s in (0 : ℝ)..1, g s * Gamma R s) + θ * δ := by
  obtain ⟨e, he, i0, hi⟩ := load_lim h hg b hδ
  have ht := tail_cone hg hb
  set B := tail b g 0
  have hB : 0 ≤ B := ht.nonneg (left_mem_Icc.2 zero_le_one)
  refine ⟨e / (2 * (B + 1)), by positivity, fun θ h0 h1 hc => ?_⟩
  rw [le_div_iff₀ (by positivity)] at h1
  set Q := fun t => R t + σ * θ * tail b g t
  have he' : 0 < min (θ * δ / 2) (e / 2) := by positivity
  obtain ⟨M0, hM0⟩ := hi i0 le_rfl
  obtain ⟨M, hM, hM1, S, hS, hv⟩ := good hc he' (K := 2 ^ i0) (by positivity) M0
  set W := canon (2 ^ i0 * M) (mesh (2 ^ i0 * M))
  have hn : 0 < 2 ^ i0 * M := by positivity
  have v1 := hv.trans (min_le_left _ _)
  have v2 := hv.trans (min_le_right _ _)
  set ℓ := W.load (tail b g) S
  have l1 : ℓ ≤ B := by
    have := Walk.load_le (W := W) (β := tail b g) (β' := fun _ => B) (δ := 0) hn hS fun k _ => by
      rw [add_zero]; exact ht.le_zero (node_mem _ _)
    rwa [Walk.load_const, add_zero] at this
  have l0 : 0 ≤ ℓ := by
    have := Walk.load_le (W := W) (β := fun _ => 0) (β' := tail b g) (δ := 0) hn hS fun k _ => by
      rw [add_zero]; exact ht.nonneg (node_mem _ _)
    rwa [Walk.load_const, add_zero] at this
  have sc : W.score Q S = W.score R S + σ * θ / 2 * ℓ := by
    have := W.load_add R (tail b g) 1 (σ * θ) S
    simp only [one_mul] at this
    unfold Walk.score
    simp only [Q]
    rw [this]; ring
  have σ' := abs_le.1 hσ
  have q1 : |σ * θ / 2 * ℓ| ≤ θ * B / 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos h0, abs_of_nonneg l0, abs_two]
    have : |σ| * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right hσ h0.le
    calc _ ≤ 1 * θ / 2 * B := by gcongr
      _ = _ := by ring
  have vl : value R ≤ value Q + θ * B / 2 := by
    refine value_lip hc fun t ht' => ?_
    have a1 := ht.nonneg ht'
    have a2 := ht.le_zero ht'
    have : -(θ * B) ≤ σ * θ * tail b g t := by
      have h2 : |σ * θ * tail b g t| ≤ θ * B := by
        rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_nonneg a1]
        calc _ ≤ 1 * θ * B := by gcongr
          _ = _ := by ring
      exact (abs_le.1 h2).1
    simp only [Q]; linarith
  have q1' := abs_le.1 q1
  have hθB : θ * B ≤ e / 2 := by nlinarith
  have k := hM0 M hM hM1 _ rfl W S hS (by linarith)
  have k' := abs_le.1 k
  have sv := score_le_value h hn W hS
  have : σ * (ℓ - (b + ∫ s in (0 : ℝ)..1, g s * Gamma R s)) ≤ δ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc _ ≤ 1 * δ := mul_le_mul hσ k (abs_nonneg _) zero_le_one
      _ = δ := one_mul _
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ θ / 2)
  nlinarith

lemma ioo_ae : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s h1 h2
  rw [uIoc_of_le zero_le_one] at h2
  exact ⟨h2.1, h2.2.lt_of_ne h1⟩

/-- Fatou's lemma on the unit interval. -/
lemma fatou {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {C : ℝ} (hi : ∀ n, IntervalIntegrable (f n) volume 0 1)
    (h0 : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f n t) (hC : ∀ n, ∫ t in (0 : ℝ)..1, f n t ≤ C)
    (hl : ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => f n t) atTop (𝓝 (F t))) :
    IntervalIntegrable F volume 0 1 ∧ ∫ t in (0 : ℝ)..1, F t ≤ C := by
  set ν := volume.restrict (Ι (0 : ℝ) 1) with hν
  have ae : ∀ᵐ t ∂ν, t ∈ Ioo (0 : ℝ) 1 := (ae_restrict_iff' measurableSet_uIoc).2 ioo_ae
  have i1 : ∀ n, Integrable (f n) ν := fun n => intervalIntegrable_iff.1 (hi n)
  have m : AEStronglyMeasurable F ν := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (i1 n).aestronglyMeasurable) (ae.mono fun t ht => hl t ht)
  have F0 : ∀ᵐ t ∂ν, 0 ≤ F t := ae.mono fun t ht => ge_of_tendsto' (hl t ht) fun n => h0 n t ht
  have eq : ∀ G : ℝ → ℝ, ∫ t in (0 : ℝ)..1, G t = ∫ t, G t ∂ν := fun G => by
    rw [intervalIntegral.integral_of_le zero_le_one, hν, uIoc_of_le zero_le_one]
  have C0 : 0 ≤ C := le_trans (by
    rw [eq]; exact integral_nonneg_of_ae (ae.mono fun t ht => h0 0 t ht)) (hC 0)
  have key : ∫⁻ t, ENNReal.ofReal (F t) ∂ν ≤ ENNReal.ofReal C := by
    have e1 : ∫⁻ t, ENNReal.ofReal (F t) ∂ν =
        ∫⁻ t, liminf (fun n => ENNReal.ofReal (f n t)) atTop ∂ν := by
      refine lintegral_congr_ae (ae.mono fun t ht => ?_)
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hl t ht)).liminf_eq.symm
    rw [e1]
    refine (lintegral_liminf_le' fun n => (i1 n).aemeasurable.ennreal_ofReal).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun x hx => ?_
    obtain ⟨n, hn⟩ := hx.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (i1 n) (ae.mono fun t ht => h0 n t ht), ← eq]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hi' : Integrable F ν := by
    refine ⟨m, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal F0]
    exact key.trans_lt ENNReal.ofReal_lt_top
  refine ⟨intervalIntegrable_iff.2 hi', ?_⟩
  rw [eq, integral_eq_lintegral_of_nonneg_ae F0 m]
  exact ENNReal.toReal_le_of_le_ofReal C0 key

lemma Rate.meas (h : Rate R) {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hβ : ContinuousOn β (Icc 0 1)) :
    AEStronglyMeasurable (fun t => f (R t) (β t)) (volume.restrict (Ι (0 : ℝ) 1)) := by
  have : ContinuousOn (fun t => f (R t) (β t)) (Icc 0 1) :=
    hf.comp_continuousOn (h.cont.prodMk hβ)
  rw [uIoc_of_le zero_le_one]
  exact (this.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

lemma Rate.cont_inv (h : Rate R) : ContinuousOn (fun t => 1 / R t) (Ico 0 1) :=
  continuousOn_const.div (h.cont.mono Ico_subset_Icc_self) fun t ht => (h.pos t ht).ne'

/-- Raising an optimal reciprocal price cannot help. -/
theorem raise (h : Best u R) (hg : Wedge g) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => u ^ 2 * (tail b g t / R t ^ 2)) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, u ^ 2 * (tail b g t / R t ^ 2) ≤
        b + ∫ s in (0 : ℝ)..1, g s * Gamma R s := by
  have hR := h.1
  have hT := tail_cone hg hb
  set β := tail b g
  set ℓ := b + ∫ s in (0 : ℝ)..1, g s * Gamma R s
  have rate : ∀ θ : ℝ, 0 ≤ θ → Rate fun t => R t + θ * β t := fun θ hθ =>
    { toCone := hR.toCone.add (hT.smul hθ)
      pos := fun t ht => add_pos_of_pos_of_nonneg (hR.pos t ht)
        (mul_nonneg hθ (hT.nonneg (Ico_subset_Icc_self ht)))
      inv := by
        have c := hR.toCone.add (hT.smul hθ)
        refine hR.inv.mono_fun ?_ ?_
        · have p : ContinuousOn (fun t => 1 / (R t + θ * β t)) (Ioo 0 1) := by
            refine continuousOn_const.div (c.cont.mono Ioo_subset_Icc_self) fun t ht => ?_
            exact (add_pos_of_pos_of_nonneg (hR.pos t (Ioo_subset_Ico_self ht))
              (mul_nonneg hθ (hT.nonneg (Ioo_subset_Icc_self ht)))).ne'
          rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
          exact p.aestronglyMeasurable measurableSet_Ioo
        · rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
          filter_upwards [ioo_ae] with t ht ht'
          have a := hR.pos t (Ioo_subset_Ico_self (ht ht'))
          have a2 := mul_nonneg hθ (hT.nonneg (Ioo_subset_Icc_self (ht ht')))
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
            abs_of_pos (by positivity)]
          exact one_div_le_one_div_of_le a (by linarith) }
  -- the loss density at step `θ`
  set f : ℝ → ℝ → ℝ := fun θ t => u ^ 2 * (β t / (R t * (R t + θ * β t)))
  have fi : ∀ θ > 0, IntervalIntegrable (f θ) volume 0 1 ∧
      θ / 2 * ∫ t in (0 : ℝ)..1, f θ t =
        u ^ 2 / 2 * ((∫ t in (0 : ℝ)..1, 1 / R t) - ∫ t in (0 : ℝ)..1, 1 / (R t + θ * β t)) := by
    intro θ hθ
    have i1 := (hR.inv.sub (rate θ hθ.le).inv).const_mul (u ^ 2 / θ)
    have e : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 →
        u ^ 2 / θ * (1 / R t - 1 / (R t + θ * β t)) = f θ t := by
      filter_upwards [ioo_ae] with t ht ht'
      have a := (hR.pos t (Ioo_subset_Ico_self (ht ht'))).ne'
      have a2 := ((rate θ hθ.le).pos t (Ioo_subset_Ico_self (ht ht'))).ne'
      simp only [f]
      field_simp
      ring
    refine ⟨(intervalIntegrable_congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 e)).1 i1, ?_⟩
    rw [← intervalIntegral.integral_congr_ae e, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hR.inv (rate θ hθ.le).inv]
    field_simp
  have f0 : ∀ θ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f θ t := fun θ hθ t ht => by
    have a := hR.pos t (Ioo_subset_Ico_self ht)
    have a1 := hT.nonneg (Ioo_subset_Icc_self ht)
    simp only [f]; positivity
  have fl : ∀ θ > 0, ∫ t in (0 : ℝ)..1, f θ t ≤ ℓ := fun θ1 h1 => by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨θ0, h0, hv⟩ := value_var hR.toCone hg hb (σ := 1) (by simp) (half_pos hδ)
    set θ := min θ0 θ1
    have hθ : 0 < θ := lt_min h0 h1
    have r := rate θ hθ.le
    have v := hv θ hθ (min_le_left _ _) (by simpa only [one_mul] using r.toCone)
    simp only [one_mul] at v
    have o := h.2 _ r
    unfold total at o
    have e := (fi θ hθ).2
    have k : θ / 2 * ∫ t in (0 : ℝ)..1, f θ t ≤ θ / 2 * (ℓ + δ) := by
      rw [e]; simp only [ℓ]; linarith
    have k' := le_of_mul_le_mul_left k (by positivity)
    refine le_trans ?_ k'
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (fi θ1 h1).1 (fi θ hθ).1 ?_
    intro t ht
    have a := hR.pos t (Ioo_subset_Ico_self ht)
    have a1 := hT.nonneg (Ioo_subset_Icc_self ht)
    have a2 : θ * β t ≤ θ1 * β t := mul_le_mul_of_nonneg_right (min_le_right _ _) a1
    have a3 : 0 ≤ θ * β t := mul_nonneg hθ.le a1
    simp only [f]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
    exact div_le_div_of_nonneg_left a1 (by positivity) (mul_le_mul_of_nonneg_left (by linarith) a.le)
  refine fatou (f := fun n : ℕ => f (1 / (n + 1))) (fun n => (fi _ (by positivity)).1)
    (fun n => f0 _ (by positivity)) (fun n => fl _ (by positivity)) fun t ht => ?_
  have a := hR.pos t (Ioo_subset_Ico_self ht)
  have l1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have l2 : Tendsto (fun n : ℕ => R t * (R t + 1 / (n + 1) * β t)) atTop (𝓝 (R t * (R t + 0 * β t))) :=
    ((l1.mul_const _).const_add _).const_mul _
  have l3 := (tendsto_const_nhds (x := β t)).div l2 (by rw [zero_mul, add_zero]; positivity)
  have e : R t * (R t + 0 * β t) = R t ^ 2 := by ring
  rw [e] at l3
  exact l3.const_mul _

/-- Scaling down an optimal reciprocal price cannot help. -/
theorem lower (h : Best u R) (hg : Wedge g) (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) g t) :
    R 1 + ∫ s in (0 : ℝ)..1, g s * Gamma R s ≤ u ^ 2 * ∫ t in (0 : ℝ)..1, 1 / R t := by
  have hR := h.1
  set I := ∫ t in (0 : ℝ)..1, 1 / R t
  have hI : 0 ≤ I := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (f := fun _ => (0 : ℝ)) (μ := volume) (by simp) hR.inv fun t ht =>
        (one_div_pos.2 (hR.pos t (Ioo_subset_Ico_self ht))).le
    rwa [intervalIntegral.integral_zero] at this
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨θ0, h0, hv⟩ := value_var hR.toCone hg hR.last (σ := -1) (by simp) (δ := δ / 4)
    (by positivity)
  set θ := min (min θ0 (1 / 2)) (δ / (4 * (u ^ 2 * I + 1))) with hθd
  have hθ : 0 < θ := by positivity
  have t1 : θ ≤ θ0 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : θ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : θ * (4 * (u ^ 2 * I + 1)) ≤ δ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have eq : ∀ t ∈ Icc (0 : ℝ) 1, R t + -1 * θ * tail (R 1) g t = (1 - θ) * R t := fun t ht => by
    rw [← e t ht]; ring
  have c := hR.toCone.smul (a := 1 - θ) (by linarith)
  have v := hv θ hθ t1 (c.congr eq)
  rw [value_congr c eq] at v
  have r : Rate fun t => (1 - θ) * R t :=
    { toCone := c
      pos := fun t ht => mul_pos (by linarith) (hR.pos t ht)
      inv := by
        have := hR.inv.const_mul (1 / (1 - θ))
        refine this.congr fun t _ => ?_
        rw [one_div_mul_one_div] }
  have o := h.2 _ r
  have e2 : ∫ t in (0 : ℝ)..1, 1 / ((1 - θ) * R t) = 1 / (1 - θ) * I := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact (one_div_mul_one_div _ _).symm
  unfold total at o
  rw [e2] at o
  have b1 : 1 / (1 - θ) ≤ 1 + θ + 2 * θ ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg θ) (by linarith : 0 ≤ 1 - 2 * θ)]
  have b2 : u ^ 2 / 2 * (1 / (1 - θ) * I) ≤ u ^ 2 / 2 * ((1 + θ + 2 * θ ^ 2) * I) := by gcongr
  have b3 : θ * (θ * (4 * (u ^ 2 * I + 1))) ≤ θ * δ := mul_le_mul_of_nonneg_left t3 hθ.le
  have k : θ * (R 1 + ∫ s in (0 : ℝ)..1, g s * Gamma R s) ≤ θ * (u ^ 2 * I + δ) := by
    have : 0 ≤ θ ^ 2 := sq_nonneg θ
    linarith
  exact le_of_mul_le_mul_left k hθ

end GaussianRounds

#print axioms GaussianRounds.raise
#print axioms GaussianRounds.lower
