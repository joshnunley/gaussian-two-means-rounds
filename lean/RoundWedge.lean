import RoundFollow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.Floor

/-! Prices as tail integrals of their slopes, and the limit of the loads of nearly optimal signs. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

/-- Integrable nonnegative nondecreasing functions on the unit interval. -/
structure Wedge (g : ℝ → ℝ) : Prop where
  mono : MonotoneOn g (Ioo 0 1)
  nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ g t
  int : IntervalIntegrable g volume 0 1

/-- The function with end value `b` and slope `-g`. -/
def tail (b : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := b + ∫ s in t..1, g s

variable {g : ℝ → ℝ} {b : ℝ}

lemma Wedge.int_sub (hg : Wedge g) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable g volume s t :=
  hg.int.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
    (by rwa [uIcc_of_le zero_le_one]))

lemma tail_sub (hg : Wedge g) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    tail b g s - tail b g t = ∫ r in s..t, g r := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have := intervalIntegral.integral_add_adjacent_intervals (hg.int_sub hs ht) (hg.int_sub ht h1)
  unfold tail; linarith

lemma tail_one : tail b g 1 = b := by simp [tail]

lemma Wedge.int_nonneg (hg : Wedge g) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    0 ≤ ∫ r in s..t, g r := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hst
    (f := fun _ => (0 : ℝ)) (g := g) (μ := volume) (by simp)
    (hg.int_sub ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩)
    fun x hx => hg.nonneg x ⟨hs.trans_lt hx.1, hx.2.trans_le ht⟩
  simpa using h

theorem tail_cone (hg : Wedge g) (hb : 0 ≤ b) : Cone (tail b g) where
  last := by rw [tail_one]; exact hb
  anti s hs t ht hst := by
    have := tail_sub (b := b) hg hs ht
    linarith [hg.int_nonneg hs.1 hst ht.2]
  cont := by
    refine continuousOn_const.add ?_
    have h : IntegrableOn g (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg.int
    have := intervalIntegral.continuousOn_primitive_interval_left h
    rwa [uIcc_of_le zero_le_one] at this
  conc := by
    refine concaveOn_of_slope_anti_adjacent (convex_Icc 0 1) fun {x y z} hx hz hxy hyz => ?_
    have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
    have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
    have a1 := tail_sub (b := b) hg hx hy
    have a2 := tail_sub (b := b) hg hy hz
    have b1 := intervalIntegral.integral_mono_on_of_le_Ioo hxy.le (f := g) (g := fun _ => g y)
      (μ := volume) (hg.int_sub hx hy) (by simp) fun r hr =>
        hg.mono ⟨hx.1.trans_lt hr.1, hr.2.trans hy'.2⟩ hy' hr.2.le
    have b2 := intervalIntegral.integral_mono_on_of_le_Ioo hyz.le (f := fun _ => g y) (g := g)
      (μ := volume) (by simp) (hg.int_sub hy hz) fun r hr =>
        hg.mono hy' ⟨hy'.1.trans hr.1, hr.2.trans_le hz.2⟩ hr.1.le
    simp only [intervalIntegral.integral_const, smul_eq_mul] at b1 b2
    have c1 : (tail b g z - tail b g y) / (z - y) ≤ -g y := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have c2 : -g y ≤ (tail b g y - tail b g x) / (y - x) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact c1.trans c2

/-- Every price is the tail integral of its slope. -/
theorem cone_tail {β : ℝ → ℝ} (h : Cone β) :
    ∃ g, Wedge g ∧ ∀ t ∈ Icc (0 : ℝ) 1, β t = tail (β 1) g t := by
  have hc : ConvexOn ℝ (Icc 0 1) (-β) := h.conc.neg
  set g := fun t => derivWithin (-β) (Ioi t) t with hgd
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (-β) (g x) (Ioi x) x := fun x hx =>
    hc.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Icc])
  have h0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x := fun x hx => by
    have a := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hd x hx)
    refine ge_of_tendsto a ?_
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith [hy.1])
    have := h.anti (Ioo_subset_Icc_self hx) ⟨hx.1.le.trans hy.1.le, hy.2.le⟩ hy.1.le
    simp only [Pi.neg_apply]; linarith
  have hi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (intervalIntegral.integrableOn_deriv_right_of_nonneg h.cont.neg hd h0)
  have hg : Wedge g := ⟨by
    have := hc.monotoneOn_rightDeriv
    rwa [interior_Icc] at this, h0, hi⟩
  refine ⟨g, hg, fun t ht => ?_⟩
  have a := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.2
    (h.cont.neg.mono (Icc_subset_Icc_left ht.1)) (fun x hx => hd x ⟨ht.1.trans_lt hx.1, hx.2⟩)
    (hg.int_sub ht (right_mem_Icc.2 zero_le_one))
  rw [tail, a]
  simp only [Pi.neg_apply]; ring

lemma Wedge.mul (hg : Wedge g) {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    IntervalIntegrable (fun s => g s * F s) volume 0 1 := by
  rw [intervalIntegrable_iff]
  refine ((intervalIntegrable_iff.1 hg.int).bdd_mul (c := C) hF.aestronglyMeasurable
    (Eventually.of_forall hC)).congr (Eventually.of_forall fun x => mul_comm _ _)

lemma floor_meas (N : ℕ) (G : ℕ → ℝ) : Measurable fun s : ℝ => G ⌊s * N⌋₊ :=
  (measurable_of_countable G).comp (Nat.measurable_floor.comp (measurable_id.mul_const _))

/-- The load as an integral against the slope. -/
theorem load_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 0 < N) {d : ℕ → ℝ≥0} (W : Walk μ N d) (hg : Wedge g) (S : Ω → ℝ) :
    W.load (tail b g) S = b + ∫ s in (0 : ℝ)..1, g s * W.Gam S ⌊s * N⌋₊ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hG : IntervalIntegrable (fun s => g s * W.Gam S ⌊s * N⌋₊) volume 0 1 :=
    hg.mul (floor_meas N _) (C := 1) fun s => by
      rw [abs_of_nonneg (Walk.Gam_nonneg _ _)]; exact Walk.Gam_le _ _
  have hm : ∀ k ≤ N, (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast hk)⟩
  have e := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun s => g s * W.Gam S ⌊s * N⌋₊) (a := fun k : ℕ => (k : ℝ) / N) (n := N)
    fun k hk => hG.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact hm k hk.le)
      (by rw [uIcc_of_le zero_le_one]; exact hm (k + 1) hk))
  simp only [Nat.cast_zero, zero_div, div_self hN'.ne'] at e
  rw [← e, Walk.load, tail_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [tail_sub hg (node_mem _ _) (node_mem _ _), node_of_le hk'.le, node_of_le hk',
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (((k + 1 : ℕ) : ℝ) / N)] with s hs hs'
  have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by gcongr; exact k.le_succ
  rw [uIoc_of_le hle] at hs'
  have : ⌊s * N⌋₊ = k := by
    have h1 := (div_lt_iff₀ hN').1 hs'.1
    have h2 := (lt_div_iff₀ hN').1 (hs'.2.lt_of_ne hs)
    push_cast at h2
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h1.le)).2 ⟨h1.le, h2⟩
  rw [this]

/-- Limiting curve extended to a monotone function on the line. -/
def ext (β : ℝ → ℝ) (t : ℝ) : ℝ := if t < 0 then 0 else if t < 1 then Gamma β t else 1

lemma ext_mono {β : ℝ → ℝ} (h : Cone β) : Monotone (ext β) := by
  intro s t hst
  unfold ext
  split_ifs with a1 a2 a3 a4 a5 a6
  · exact le_rfl
  · exact (Gamma_mem h (not_lt.1 a2) a3).1
  · exact zero_le_one
  · linarith
  · exact Gamma_mono h ⟨not_lt.1 a1, a4⟩ ⟨not_lt.1 a5, a6⟩ hst
  · exact (Gamma_mem h (not_lt.1 a1) a4).2
  · linarith
  · linarith
  · exact le_rfl

lemma ext_eq {β : ℝ → ℝ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : ext β t = Gamma β t := by
  unfold ext; rw [if_neg (not_lt.2 h0), if_pos h1]

/-- Upper companion of the flow, one step later. -/
def above (β : ℝ → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  if ⌊s * 2 ^ i⌋₊ + 1 < 2 ^ i then chain (slope β (2 ^ i)) (2 ^ i) (⌊s * 2 ^ i⌋₊ + 1) else 1

lemma above_eq {β : ℝ → ℝ} {i : ℕ} {s : ℝ} (hs : 0 ≤ s) (h : s + 1 / 2 ^ i < 1) :
    above β i s = flow β i (s + 1 / 2 ^ i) := by
  have e : (s + 1 / 2 ^ i) * 2 ^ i = s * 2 ^ i + 1 := by field_simp
  have f : ⌊(s + 1 / 2 ^ i) * 2 ^ i⌋₊ = ⌊s * 2 ^ i⌋₊ + 1 := by
    rw [e]; exact Nat.floor_add_one (by positivity)
  have := floor_lt (by positivity : 0 ≤ s + 1 / 2 ^ i) h i
  rw [f] at this
  rw [above, if_pos this, flow, f]

lemma above_lim {β : ℝ → ℝ} (h : Cone β) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (hc : ContinuousAt (ext β) s) : Tendsto (fun i => above β i s) atTop (𝓝 (Gamma β s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hz : Tendsto (fun i : ℕ => (1 : ℝ) / 2 ^ i) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa [one_div, inv_pow] using this
  obtain ⟨r, hr, hc⟩ := Metric.continuousAt_iff.1 hc (ε / 4) (by positivity)
  set s' := s + min (r / 2) ((1 - s) / 2)
  have hm : 0 < min (r / 2) ((1 - s) / 2) := lt_min (by positivity) (by linarith)
  have hs' : s' < 1 := by
    have := min_le_right (r / 2) ((1 - s) / 2); simp only [s']; linarith
  have g1 : Gamma β s' ≤ Gamma β s + ε / 4 := by
    have := hc (x := s') (by
      rw [Real.dist_eq]; simp only [s']; rw [add_sub_cancel_left, abs_of_pos hm]
      exact (min_le_left _ _).trans_lt (by linarith))
    rw [ext_eq (by simp only [s']; linarith) hs', ext_eq h0.le h1, Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  obtain ⟨i0, hi0⟩ := flow_cauchy h (ε := ε / 4) (by positivity)
  obtain ⟨i1, hi1⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds hm))
  obtain ⟨i2, hi2⟩ := eventually_atTop.1 ((flow_lim h (by simp only [s']; linarith) hs').eventually
    (gt_mem_nhds (by linarith : Gamma β s' < Gamma β s' + ε / 4)))
  obtain ⟨i3, hi3⟩ := eventually_atTop.1 ((flow_lim h h0.le h1).eventually
    (lt_mem_nhds (by linarith : Gamma β s - ε / 4 < Gamma β s)))
  refine ⟨max (max i0 i1) (max i2 i3), fun i hi => ?_⟩
  have j0 := hi0 i (by omega)
  have j1 := hi1 i (by omega)
  have j2 := hi2 i (by omega)
  have j3 := hi3 i (by omega)
  have hp : (0 : ℝ) < 1 / 2 ^ i := by positivity
  rw [above_eq h0.le (by simp only [s'] at hs'; linarith)]
  have k1 := (j0 (s + 1 / 2 ^ i) s' (by linarith) (by simp only [s']; linarith) hs' i le_rfl).1
  have k2 := (j0 s (s + 1 / 2 ^ i) h0.le (by linarith) (by simp only [s'] at hs'; linarith) i
    le_rfl).1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Loads of nearly optimal signs** converge to the integral against the limiting curve. -/
theorem load_lim {R : ℝ → ℝ} (h : Cone R) (hg : Wedge g) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e > 0, ∃ i0 : ℕ, ∀ i ≥ i0, ∃ M0 : ℕ, ∀ M ≥ M0, 0 < M → ∀ n, n = 2 ^ i * M →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ n (mesh n)) (S : Ω → ℝ), W.Sign S → value R - W.score R S ≤ e →
        |W.load (tail b g) S - (b + ∫ s in (0 : ℝ)..1, g s * Gamma R s)| ≤ δ := by
  set I := ∫ s in (0 : ℝ)..1, g s
  have hI : 0 ≤ I := hg.int_nonneg le_rfl zero_le_one le_rfl
  set ε := δ / (4 * (I + 1)) with hεd
  have hε : 0 < ε := by positivity
  have hεI : ε * I ≤ δ / 4 := by
    rw [hεd, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨e, he, K0, hK0⟩ := follow h hε
  obtain ⟨i1, hi1⟩ := flow_cauchy h one_pos
  have fm : ∀ i, Measurable fun s : ℝ => flow R i s := fun i => by
    have := floor_meas (2 ^ i) (chain (slope R (2 ^ i)) (2 ^ i))
    simpa only [flow, Nat.cast_pow, Nat.cast_ofNat] using this
  have am : ∀ i, Measurable fun s : ℝ => above R i s := fun i => by
    have := floor_meas (2 ^ i) (fun k => if k + 1 < 2 ^ i then
      chain (slope R (2 ^ i)) (2 ^ i) (k + 1) else 1)
    simpa only [above, Nat.cast_pow, Nat.cast_ofNat] using this
  have fb : ∀ i ≥ i1, ∀ s ∈ Ioo (0 : ℝ) 1, |flow R i s| ≤ 2 := fun i hi s hs => by
    have := (hi1 i hi s s hs.1.le le_rfl hs.2 i le_rfl).2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have ab : ∀ i ≥ i1, ∀ s ∈ Ioo (0 : ℝ) 1, |above R i s| ≤ 2 := fun i hi s hs => by
    by_cases hc : ⌊s * 2 ^ i⌋₊ + 1 < 2 ^ i
    · have h2 : s + 1 / 2 ^ i < 1 := by
        have h3 := Nat.lt_floor_add_one (s * 2 ^ i)
        have h4 : ((⌊s * 2 ^ i⌋₊ : ℝ) + 1) + 1 ≤ 2 ^ i := by exact_mod_cast hc
        have hp : (0 : ℝ) < 2 ^ i := by positivity
        rw [← lt_sub_iff_add_lt, ← mul_lt_mul_iff_left₀ hp, sub_mul, one_div, inv_mul_cancel₀ hp.ne']
        linarith
      rw [above_eq hs.1.le h2]
      have := (hi1 i hi _ _ (by have := hs.1; positivity) le_rfl h2 i le_rfl).2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [above, if_neg hc]; norm_num
  have ioo : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s h1 h2
    rw [uIoc_of_le zero_le_one] at h2
    exact ⟨h2.1, h2.2.lt_of_ne h1⟩
  have ms : AEStronglyMeasurable g (volume.restrict (Ι (0 : ℝ) 1)) :=
    (intervalIntegrable_iff.1 hg.int).aestronglyMeasurable
  have dom : ∀ F : ℕ → ℝ → ℝ, (∀ i, Measurable (F i)) →
      (∀ i ≥ i1, ∀ s ∈ Ioo (0 : ℝ) 1, |F i s| ≤ 2) →
      (∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) 1 → Tendsto (fun i => F i s) atTop (𝓝 (Gamma R s))) →
      Tendsto (fun i => ∫ s in (0 : ℝ)..1, g s * F i s) atTop
        (𝓝 (∫ s in (0 : ℝ)..1, g s * Gamma R s)) := fun F m1 m2 m3 => by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s => g s * 2)
      (Eventually.of_forall fun i => ms.mul (m1 i).aestronglyMeasurable)
      (eventually_atTop.2 ⟨i1, fun i hi => ?_⟩) (hg.int.mul_const 2) ?_
    · filter_upwards [ioo] with s hs hs'
      have a := hs hs'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg s a)]
      exact mul_le_mul_of_nonneg_left (m2 i hi s a) (hg.nonneg s a)
    · filter_upwards [ioo, m3] with s hs hl hs'
      exact (hl (hs hs')).const_mul _
  have l1 := dom (flow R) fm fb (Eventually.of_forall fun s hs => flow_lim h hs.1.le hs.2)
  have l2 := dom (above R) am ab (by
    have := (ext_mono h).countable_not_continuousAt.ae_notMem volume
    filter_upwards [this] with s hs hs'
    exact above_lim h hs'.1 hs'.2 (not_not.1 hs))
  rw [Metric.tendsto_atTop] at l1 l2
  obtain ⟨i2, h2⟩ := l1 (δ / 4) (by positivity)
  obtain ⟨i3, h3⟩ := l2 (δ / 4) (by positivity)
  refine ⟨e, he, max (max K0 i1) (max i2 i3), fun i hi => ?_⟩
  obtain ⟨M0, hM0⟩ := hK0 (2 ^ i) ((by omega : K0 ≤ i).trans Nat.lt_two_pow_self.le)
  refine ⟨M0, fun M hM hM1 n hn Ω _ μ _ W S hS hv => ?_⟩
  have a := hM0 M hM hM1 n hn W S hS hv
  have hn0 : 0 < n := by rw [hn]; positivity
  have k2 := h2 i (by omega)
  have k3 := h3 i (by omega)
  rw [Real.dist_eq] at k2 k3
  have hGi : IntervalIntegrable (fun s => g s * W.Gam S ⌊s * n⌋₊) volume 0 1 :=
    hg.mul (floor_meas n _) (C := 1) fun s => by
      rw [abs_of_nonneg (Walk.Gam_nonneg _ _)]; exact Walk.Gam_le _ _
  have bi : ∀ F : ℝ → ℝ, Measurable F → (∀ s ∈ Ioo (0 : ℝ) 1, |F s| ≤ 2) →
      IntervalIntegrable (fun s => g s * F s) volume 0 1 := fun F m1 m2 => by
    refine (hg.int.mul_const 2).mono_fun (ms.mul m1.aestronglyMeasurable) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ioo] with s hs hs'
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using m2 s (hs hs')) (norm_nonneg _)
  have if1 := bi _ (fm i) (fb i (by omega))
  have if2 := bi _ (am i) (ab i (by omega))
  have pt : ∀ s ∈ Ioo (0 : ℝ) 1, flow R i s - ε ≤ W.Gam S ⌊s * n⌋₊ ∧
      W.Gam S ⌊s * n⌋₊ ≤ above R i s + ε := fun s hs => by
    have hk := floor_lt hs.1.le hs.2 i
    have en : (n : ℝ) = 2 ^ i * M := by rw [hn]; push_cast; ring
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM1
    have c1 : ⌊s * 2 ^ i⌋₊ * M ≤ ⌊s * n⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      rw [en, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by have := hs.1; positivity)) hM'.le
    have c2 : ⌊s * n⌋₊ ≤ (⌊s * 2 ^ i⌋₊ + 1) * M := by
      refine Nat.floor_le_of_le ?_
      push_cast
      rw [en, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le hM'.le
    refine ⟨?_, ?_⟩
    · have := (abs_le.1 (a _ hk)).1
      have := Walk.Gam_mono hS c1
      unfold flow; linarith
    · unfold above
      split_ifs with hc
      · have := (abs_le.1 (a _ hc)).2
        have := Walk.Gam_mono hS c2
        linarith
      · linarith [Walk.Gam_le (W := W) S ⌊s * n⌋₊]
  rw [load_int hn0 W hg S]
  have j1 := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (if1.sub (hg.int.mul_const ε)) hGi fun s hs => by
      have := mul_le_mul_of_nonneg_left (pt s hs).1 (hg.nonneg s hs)
      linarith
  have j2 := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hGi
    (if2.add (hg.int.mul_const ε)) fun s hs => by
      have := mul_le_mul_of_nonneg_left (pt s hs).2 (hg.nonneg s hs)
      linarith
  rw [intervalIntegral.integral_sub if1 (hg.int.mul_const ε), intervalIntegral.integral_mul_const]
    at j1
  rw [intervalIntegral.integral_add if2 (hg.int.mul_const ε), intervalIntegral.integral_mul_const]
    at j2
  have k2' := abs_lt.1 k2
  have k3' := abs_lt.1 k3
  rw [abs_le]
  constructor <;> linarith

end GaussianRounds

#print axioms GaussianRounds.load_lim
#print axioms GaussianRounds.cone_tail
