import RoundVary
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! Consequences of the first variation: the accumulated gap between the limiting curve and the
constraint is nonnegative and vanishes wherever the slope of the optimal price moves. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {β R g γ : ℝ → ℝ} {b u : ℝ}

lemma Wedge.mul_on (hg : Wedge g) {F : ℝ → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict (Ι (0 : ℝ) 1))) {C : ℝ}
    (hC : ∀ s ∈ Ioo (0 : ℝ) 1, |F s| ≤ C) :
    IntervalIntegrable (fun s => g s * F s) volume 0 1 := by
  rw [intervalIntegrable_iff]
  refine ((intervalIntegrable_iff.1 hg.int).bdd_mul (c := C) hF
    ((ae_restrict_iff' measurableSet_uIoc).2 ?_)).congr (Eventually.of_forall fun x => mul_comm _ _)
  filter_upwards [ioo_ae] with s hs hs'
  exact hC s (hs hs')

/-- Exchange of the order of integration for tail integrals. -/
theorem parts {p : ℝ → ℝ} (hg : Wedge g) (hp : IntervalIntegrable p volume 0 1) :
    ∫ t in (0 : ℝ)..1, tail b g t * p t =
      b * (∫ t in (0 : ℝ)..1, p t) + ∫ s in (0 : ℝ)..1, g s * ∫ t in (0 : ℝ)..s, p t := by
  have hc := (tail_cone (b := 0) hg le_rfl).cont
  have e0 : ∀ t, tail b g t * p t = b * p t + tail 0 g t * p t := fun t => by unfold tail; ring
  have i1 : IntervalIntegrable (fun t => tail 0 g t * p t) volume 0 1 :=
    hp.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])
  simp only [e0]
  rw [intervalIntegral.integral_add (hp.const_mul b) i1, intervalIntegral.integral_const_mul]
  congr 1
  set ν := volume.restrict (Ioc (0 : ℝ) 1) with hν
  have ip : Integrable p ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hp
  have ig : Integrable g ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg.int
  set F : ℝ → ℝ → ℝ := fun t s => {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z => p z.1 * g z.2) (t, s)
  have hF : Integrable (Function.uncurry F) (ν.prod ν) :=
    (ip.mul_prod ig).indicator (measurableSet_lt measurable_fst measurable_snd)
  have sw := integral_integral_swap hF
  have ae : ∀ᵐ t ∂ν, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have l1 : ∫ t, ∫ s, F t s ∂ν ∂ν = ∫ t in (0 : ℝ)..1, tail 0 g t * p t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (ae.mono fun t ht => ?_)
    have : ∀ s, F t s = (Ioi t).indicator (fun s => p t * g s) s := fun s => by
      simp only [F, indicator, mem_ofPred_eq, mem_Ioi]
    simp only [this]
    rw [hν, setIntegral_indicator measurableSet_Ioi, integral_const_mul]
    have e : Ioc (0 : ℝ) 1 ∩ Ioi t = Ioc t 1 := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [e, tail, zero_add, intervalIntegral.integral_of_le ht.2]
    ring
  have l2 : ∫ s, ∫ t, F t s ∂ν ∂ν = ∫ s in (0 : ℝ)..1, g s * ∫ t in (0 : ℝ)..s, p t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (ae.mono fun s hs => ?_)
    have : ∀ t, F t s = (Iio s).indicator (fun t => p t * g s) t := fun t => by
      simp only [F, indicator, mem_ofPred_eq, mem_Iio]
    simp only [this]
    rw [hν, setIntegral_indicator measurableSet_Iio, integral_mul_const]
    have e : Ioc (0 : ℝ) 1 ∩ Iio s = Ioo 0 s := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hs.2⟩, h.2⟩⟩
    rw [e, intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    ring
  rw [← l1, ← l2, sw]

/-- The constraint accumulated up to time `t`. -/
def pay (u : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, u ^ 2 / R s ^ 2

/-- Limiting curve minus the accumulated constraint. -/
def excess (u : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ := Gamma R t - pay u R t

/-- Excess accumulated after time `t`. -/
def rest (u : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in t..1, excess u R s

lemma zero_wedge : Wedge fun _ => 0 :=
  ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl, by simp⟩

lemma pay_int (h : Best u R) : IntervalIntegrable (fun t => u ^ 2 / R t ^ 2) volume 0 1 ∧
    pay u R 1 ≤ 1 := by
  have a := raise h zero_wedge (b := 1) zero_le_one
  have e : ∀ t, u ^ 2 * (tail 1 (fun _ => 0) t / R t ^ 2) = u ^ 2 / R t ^ 2 := fun t => by
    simp [tail, div_eq_mul_inv]
  simp only [e] at a
  refine ⟨a.1, a.2.trans (by simp)⟩

lemma pay_sub (h : Best u R) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    pay u R t - pay u R s = ∫ r in s..t, u ^ 2 / R r ^ 2 ∧
      IntervalIntegrable (fun r => u ^ 2 / R r ^ 2) volume s t := by
  have i : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun r => u ^ 2 / R r ^ 2) volume x y := fun hx hy =>
    (pay_int h).1.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
      (by rwa [uIcc_of_le zero_le_one]))
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have := intervalIntegral.integral_add_adjacent_intervals (i h0 hs) (i hs ht)
  exact ⟨by unfold pay; linarith, i hs ht⟩

lemma pay_mono (h : Best u R) : MonotoneOn (pay u R) (Icc 0 1) := fun s hs t ht hst => by
  have a := (pay_sub h hs ht).1
  have := intervalIntegral.integral_nonneg (μ := volume) (f := fun r => u ^ 2 / R r ^ 2) hst
    fun r _ => by positivity
  linarith

lemma pay_cont (h : Best u R) : ContinuousOn (pay u R) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval' (pay_int h).1
    (left_mem_uIcc : (0 : ℝ) ∈ [[(0 : ℝ), 1]])
  rwa [uIcc_of_le zero_le_one] at this

lemma pay_zero : pay u R 0 = 0 := by simp [pay]

lemma pay_mem (h : Best u R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pay u R t ∈ Icc (0 : ℝ) 1 := by
  have a := pay_mono h (left_mem_Icc.2 zero_le_one) ht ht.1
  have b := pay_mono h ht (right_mem_Icc.2 zero_le_one) ht.2
  rw [pay_zero] at a
  exact ⟨a, b.trans (pay_int h).2⟩

lemma excess_le (h : Best u R) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : |excess u R t| ≤ 1 := by
  have a := Gamma_mem h.1.toCone h0 h1
  have b := pay_mem h ⟨h0, h1.le⟩
  exact abs_le.2 ⟨by unfold excess; linarith [a.1, b.2], by unfold excess; linarith [a.2, b.1]⟩

lemma excess_meas (h : Best u R) :
    AEStronglyMeasurable (excess u R) (volume.restrict (Ι (0 : ℝ) 1)) := by
  refine AEStronglyMeasurable.sub ?_ ?_
  · refine (ext_mono h.1.toCone).measurable.aestronglyMeasurable.congr
      ((ae_restrict_iff' measurableSet_uIoc).2 ?_)
    filter_upwards [ioo_ae] with s hs hs'
    exact ext_eq (hs hs').1.le (hs hs').2
  · rw [uIoc_of_le zero_le_one]
    exact ((pay_cont h).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

lemma excess_int (h : Best u R) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (excess u R) volume s t := by
  have one : Wedge fun _ => 1 := ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => zero_le_one, by simp⟩
  have := one.mul_on (excess_meas h) fun s hs => excess_le h hs.1.le hs.2
  simp only [one_mul] at this
  exact this.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
    (by rwa [uIcc_of_le zero_le_one]))

lemma rest_sub (h : Best u R) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    rest u R s - rest u R t = ∫ r in s..t, excess u R r := by
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have := intervalIntegral.integral_add_adjacent_intervals (excess_int h hs ht) (excess_int h ht h1)
  unfold rest; linarith

/-- First variation in every admissible direction. -/
theorem test_ge (h : Best u R) (hg : Wedge g) (hb : 0 ≤ b) :
    0 ≤ b * (1 - pay u R 1) + ∫ s in (0 : ℝ)..1, g s * excess u R s := by
  have a := (raise h hg hb).2
  have e : ∀ t, u ^ 2 * (tail b g t / R t ^ 2) = tail b g t * (u ^ 2 / R t ^ 2) := fun t => by ring
  simp only [e] at a
  rw [parts hg (pay_int h).1] at a
  have i1 : IntervalIntegrable (fun s => g s * Gamma R s) volume 0 1 := by
    refine hg.mul_on (C := 1) ?_ fun s hs => ?_
    · refine (ext_mono h.1.toCone).measurable.aestronglyMeasurable.congr
        ((ae_restrict_iff' measurableSet_uIoc).2 ?_)
      filter_upwards [ioo_ae] with s hs hs'
      exact ext_eq (hs hs').1.le (hs hs').2
    · have := Gamma_mem h.1.toCone hs.1.le hs.2
      rw [abs_of_nonneg this.1]; exact this.2
  have i2 : IntervalIntegrable (fun s => g s * pay u R s) volume 0 1 := by
    refine hg.mul_on (C := 1) ?_ fun s hs => ?_
    · rw [uIoc_of_le zero_le_one]
      exact ((pay_cont h).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · have := pay_mem h (Ioo_subset_Icc_self hs)
      rw [abs_of_nonneg this.1]; exact this.2
  have e2 : ∀ s, g s * excess u R s = g s * Gamma R s - g s * pay u R s := fun s => by
    unfold excess; ring
  simp only [e2]
  rw [intervalIntegral.integral_sub i1 i2]
  change b * pay u R 1 + ∫ s in (0 : ℝ)..1, g s * pay u R s ≤ _ at a
  linarith

/-- First variation vanishes along both parts of a splitting of the optimal price. -/
theorem test_eq (h : Best u R) (hγ : Wedge γ) (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    {b1 b2 : ℝ} {g1 g2 : ℝ → ℝ} (h1 : Wedge g1) (h2 : Wedge g2) (k1 : 0 ≤ b1) (k2 : 0 ≤ b2)
    (hb : b1 + b2 = R 1) (hs : ∀ t ∈ Ioo (0 : ℝ) 1, g1 t + g2 t = γ t) :
    b1 * (1 - pay u R 1) + ∫ s in (0 : ℝ)..1, g1 s * excess u R s = 0 := by
  have a1 := test_ge h h1 k1
  have a2 := test_ge h h2 k2
  have a3 := lower h hγ e
  have t1 : u ^ 2 * ∫ t in (0 : ℝ)..1, 1 / R t =
      ∫ t in (0 : ℝ)..1, tail (R 1) γ t * (u ^ 2 / R t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ioo_ae] with t ht ht'
    have := (h.1.pos t (Ioo_subset_Ico_self (ht ht'))).ne'
    rw [← e t (Ioo_subset_Icc_self (ht ht'))]
    field_simp
  rw [t1, parts hγ (pay_int h).1] at a3
  change _ ≤ R 1 * pay u R 1 + ∫ s in (0 : ℝ)..1, γ s * pay u R s at a3
  have im : ∀ {g F : ℝ → ℝ}, Wedge g → AEStronglyMeasurable F (volume.restrict (Ι (0 : ℝ) 1)) →
      (∀ s ∈ Ioo (0 : ℝ) 1, |F s| ≤ 1) → IntervalIntegrable (fun s => g s * F s) volume 0 1 :=
    fun hg hF hC => hg.mul_on hF hC
  have m1 : AEStronglyMeasurable (Gamma R) (volume.restrict (Ι (0 : ℝ) 1)) := by
    refine (ext_mono h.1.toCone).measurable.aestronglyMeasurable.congr
      ((ae_restrict_iff' measurableSet_uIoc).2 ?_)
    filter_upwards [ioo_ae] with s hs hs'
    exact ext_eq (hs hs').1.le (hs hs').2
  have m2 : AEStronglyMeasurable (pay u R) (volume.restrict (Ι (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact ((pay_cont h).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have i1 := im hγ m1 fun s hs => by
    have := Gamma_mem h.1.toCone hs.1.le hs.2
    rw [abs_of_nonneg this.1]; exact this.2
  have i2 := im hγ m2 fun s hs => by
    have := pay_mem h (Ioo_subset_Icc_self hs)
    rw [abs_of_nonneg this.1]; exact this.2
  have j1 := im h1 (excess_meas h) fun s hs => excess_le h hs.1.le hs.2
  have j2 := im h2 (excess_meas h) fun s hs => excess_le h hs.1.le hs.2
  have t2 : (∫ s in (0 : ℝ)..1, g1 s * excess u R s) + ∫ s in (0 : ℝ)..1, g2 s * excess u R s =
      (∫ s in (0 : ℝ)..1, γ s * Gamma R s) - ∫ s in (0 : ℝ)..1, γ s * pay u R s := by
    rw [← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ioo_ae] with t ht ht'
    rw [← hs t (ht ht')]
    unfold excess; ring
  have t3 : b1 * (1 - pay u R 1) + b2 * (1 - pay u R 1) = R 1 * (1 - pay u R 1) := by
    rw [← hb]; ring
  linarith

lemma rest_nonneg (h : Best u R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ rest u R t := by
  have w : Wedge ((Ici t).indicator fun _ => 1) := by
    refine ⟨fun x _ y _ hxy => ?_, fun x _ => indicator_nonneg (fun _ _ => zero_le_one) x, ?_⟩
    · by_cases hx : t ≤ x
      · rw [indicator_of_mem (mem_Ici.2 hx), indicator_of_mem (mem_Ici.2 (hx.trans hxy))]
      · rw [indicator_of_notMem (by simpa using hx)]
        exact indicator_nonneg (fun _ _ => zero_le_one) y
    · rw [intervalIntegrable_iff]
      exact (intervalIntegrable_iff.1 (by simp : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 1)).indicator
        measurableSet_Ici
  have a := test_ge h w le_rfl
  rw [zero_mul, zero_add, ← intervalIntegral.integral_add_adjacent_intervals (b := t)] at a
  · have e1 : ∫ s in (0 : ℝ)..t, (Ici t).indicator (fun _ => 1) s * excess u R s = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      filter_upwards [Measure.ae_ne volume t] with s hs hs'
      rw [uIoc_of_le ht.1] at hs'
      rw [indicator_of_notMem (by simpa using hs'.2.lt_of_ne hs), zero_mul]
    have e2 : ∫ s in t..1, (Ici t).indicator (fun _ => 1) s * excess u R s = rest u R t := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.2] at hs
      rw [indicator_of_mem (mem_Ici.2 hs.1), one_mul]
    rw [e1, e2, zero_add] at a
    exact a
  · have := w.mul_on (excess_meas h) fun s hs => excess_le h hs.1.le hs.2
    exact this.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le zero_le_one]))
  · have := w.mul_on (excess_meas h) fun s hs => excess_le h hs.1.le hs.2
    exact this.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one]) right_mem_uIcc)

/-- Excess weighted by the part of the slope above a level vanishes. -/
lemma clip (h : Best u R) (hγ : Wedge γ) (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) {p : ℝ}
    (hp : 0 ≤ p) : Wedge (fun t => max (γ t - p) 0) ∧
      ∫ s in (0 : ℝ)..1, max (γ s - p) 0 * excess u R s = 0 := by
  have ms : AEStronglyMeasurable γ (volume.restrict (Ι (0 : ℝ) 1)) :=
    (intervalIntegrable_iff.1 hγ.int).aestronglyMeasurable
  have dom : ∀ F : ℝ → ℝ, Continuous F → (∀ x, 0 ≤ x → 0 ≤ F x ∧ F x ≤ x) →
      IntervalIntegrable (fun t => F (γ t)) volume 0 1 := fun F hF hx => by
    refine hγ.int.mono_fun (hF.comp_aestronglyMeasurable ms) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ioo_ae] with s hs hs'
    have := hx _ (hγ.nonneg s (hs hs'))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg this.1,
      abs_of_nonneg (hγ.nonneg s (hs hs'))]
    exact this.2
  have w1 : Wedge fun t => max (γ t - p) 0 :=
    ⟨fun x hx y hy hxy => max_le_max_right _ (sub_le_sub_right (hγ.mono hx hy hxy) _),
      fun _ _ => le_max_right _ _,
      dom (fun x => max (x - p) 0) (by fun_prop) fun x hx => ⟨le_max_right _ _, max_le (by linarith) hx⟩⟩
  have w2 : Wedge fun t => min (γ t) p :=
    ⟨fun x hx y hy hxy => min_le_min_right _ (hγ.mono hx hy hxy),
      fun t ht => le_min (hγ.nonneg t ht) hp,
      dom (fun x => min x p) (by fun_prop) fun x hx => ⟨le_min hx hp, min_le_left _ _⟩⟩
  refine ⟨w1, ?_⟩
  have := test_eq h hγ e w1 w2 le_rfl h.1.last (zero_add _) fun t _ => by
    rcases le_total (γ t) p with hc | hc
    · rw [max_eq_right (by linarith), min_eq_left hc, zero_add]
    · rw [max_eq_left (by linarith), min_eq_right hc]; ring
  rwa [zero_mul, zero_add] at this

/-- The accumulated excess is small just after a place where the slope has increased. -/
lemma rest_small (h : Best u R) (hγ : Wedge γ) (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    {s s' p : ℝ} (hs : 0 ≤ s) (hss : s < s') (hs' : s' < 1) (hp : 0 ≤ p) (hpγ : p < γ s')
    (hr : ∀ r ∈ Ioo 0 s, γ r ≤ p) : rest u R s' ≤ s' - s := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ms : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have ms' : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hs'.le⟩
  set p' := γ s'
  obtain ⟨w1, a1⟩ := clip h hγ e hp
  obtain ⟨w2, a2⟩ := clip h hγ e (hp.trans hpγ.le)
  set k := fun t => max (γ t - p) 0 - max (γ t - p') 0
  have ik : IntervalIntegrable (fun t => k t * excess u R t) volume 0 1 := by
    have b1 := w1.mul_on (excess_meas h) fun s hs => excess_le h hs.1.le hs.2
    have b2 := w2.mul_on (excess_meas h) fun s hs => excess_le h hs.1.le hs.2
    refine (b1.sub b2).congr fun t _ => ?_
    simp only [k]; ring
  have a3 : ∫ t in (0 : ℝ)..1, k t * excess u R t = 0 := by
    have b1 := w1.mul_on (excess_meas h) fun s hs => excess_le h hs.1.le hs.2
    have b2 := w2.mul_on (excess_meas h) fun s hs => excess_le h hs.1.le hs.2
    have : ∀ t, k t * excess u R t = max (γ t - p) 0 * excess u R t -
        max (γ t - p') 0 * excess u R t := fun t => by simp only [k]; ring
    simp only [this]
    rw [intervalIntegral.integral_sub b1 b2, a1, a2, sub_zero]
  have im : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun t => k t * excess u R t) volume x y := fun hx hy =>
    ik.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
      (by rwa [uIcc_of_le zero_le_one]))
  rw [← intervalIntegral.integral_add_adjacent_intervals (im m0 ms) (im ms m1),
    ← intervalIntegral.integral_add_adjacent_intervals (im ms ms') (im ms' m1)] at a3
  have c1 : ∫ t in (0 : ℝ)..s, k t * excess u R t = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [Measure.ae_ne volume s] with t ht ht'
    rw [uIoc_of_le hs] at ht'
    have := hr t ⟨ht'.1, ht'.2.lt_of_ne ht⟩
    simp only [k]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have c2 : ∫ t in s'..1, k t * excess u R t = (p' - p) * rest u R s' := by
    rw [rest, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht ht'
    rw [uIoc_of_le hs'.le] at ht'
    have : p' ≤ γ t := hγ.mono ⟨by linarith, hs'⟩ ⟨by linarith [ht'.1], ht'.2.lt_of_ne ht⟩ ht'.1.le
    simp only [k]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have c3 : -((p' - p) * (s' - s)) ≤ ∫ t in s..s', k t * excess u R t := by
    have : ∫ _ in s..s', -(p' - p) = -((p' - p) * (s' - s)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← this]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hss.le (by simp) (im ms ms') fun t ht => ?_
    have t0 : 0 < t := by linarith [ht.1]
    have t1 : t < 1 := by linarith [ht.2]
    have q := abs_le.1 (excess_le h t0.le t1)
    have k0 : 0 ≤ k t := sub_nonneg.2 (max_le_max_right _ (by linarith))
    have k1 : k t ≤ p' - p := by
      simp only [k]
      rcases le_total (γ t) p' with hc | hc
      · rw [max_eq_right (by linarith : γ t - p' ≤ 0), sub_zero]
        exact max_le (by linarith) (by linarith)
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    nlinarith
  rw [c1, c2] at a3
  have : (p' - p) * rest u R s' ≤ (p' - p) * (s' - s) := by linarith
  exact le_of_mul_le_mul_left this (by linarith)

end GaussianRounds

#print axioms GaussianRounds.rest_small
#print axioms GaussianRounds.rest_nonneg
