import RoundEuler
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The equation `x t = b t + ∫ γ v_x (s, x s) ds` has a solution for every continuous path `b`, as the
limit of an increasing sequence. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {β γ b x : ℝ → ℝ}

/-- Increasing approximations of a solution. -/
def climb (β γ b : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => b t - ∫ s in (0 : ℝ)..t, γ s
  | n + 1 => fun t => b t + ∫ s in (0 : ℝ)..t, γ s * drift β s (climb β γ b n s)

lemma prim_cont {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := f) (((intervalIntegrable_iff' (by simp)).1 hf))
  rwa [uIcc_of_le zero_le_one] at this

lemma climb_cont (h : Cone β) (hγ : Falls β γ) (hb : ContinuousOn b (Icc 0 1)) (n : ℕ) :
    ContinuousOn (climb β γ b n) (Icc 0 1) := by
  induction n with
  | zero => exact hb.sub (prim_cont hγ.int)
  | succ n ih =>
    exact hb.add (prim_cont (hγ.push h ih (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)))

lemma climb_mono (h : Cone β) (hγ : Falls β γ) (hb : ContinuousOn b (Icc 0 1)) (n : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) 1, climb β γ b n t ≤ climb β γ b (n + 1) t := by
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  induction n with
  | zero =>
    intro t ht
    simp only [climb]
    rw [sub_eq_add_neg, ← intervalIntegral.integral_neg]
    refine add_le_add le_rfl (intervalIntegral.integral_mono_on_of_le_Ioo ht.1 (hγ.part h0 ht).neg
      (hγ.push h (climb_cont h hγ hb 0) h0 ht) fun s hs => ?_)
    have a := (abs_le.1 (drift_abs h ⟨hs.1.le, hs.2.trans_le ht.2⟩ (climb β γ b 0 s))).1
    have c := mul_le_mul_of_nonneg_left a (hγ.pos s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩)
    simp only [climb] at c ⊢
    linarith
  | succ n ih =>
    intro t ht
    refine add_le_add le_rfl (intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      (hγ.push h (climb_cont h hγ hb n) h0 ht) (hγ.push h (climb_cont h hγ hb (n + 1)) h0 ht)
      fun s hs => ?_)
    have s1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩
    exact mul_le_mul_of_nonneg_left (drift_mono h ⟨hs.1.le, hs.2.trans_le ht.2⟩ (ih s s1)) (hγ.pos s s1)

lemma climb_le (h : Cone β) (hγ : Falls β γ) (hb : ContinuousOn b (Icc 0 1)) (n : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) 1, climb β γ b n t ≤ b t + ∫ s in (0 : ℝ)..t, γ s := by
  intro t ht
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  refine (climb_mono h hγ hb n t ht).trans (add_le_add le_rfl
    (intervalIntegral.integral_mono_on_of_le_Ioo ht.1 (hγ.push h (climb_cont h hγ hb n) h0 ht)
      (hγ.part h0 ht) fun s hs => ?_))
  have a := (abs_le.1 (drift_abs h ⟨hs.1.le, hs.2.trans_le ht.2⟩ (climb β γ b n s))).2
  exact mul_le_of_le_one_right (hγ.pos s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩) a

/-- The slope of the value function is continuous in space. -/
lemma drift_space (h : Cone β) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : Continuous (drift β t) := by
  have δ0 : 0 < 1 - t := by linarith [ht.2]
  have C0 := bound_pos h δ0
  have m : t ∈ Icc (0 : ℝ) (1 - (1 - t)) := ⟨ht.1, by linarith⟩
  exact (LipschitzWith.of_dist_le_mul (K := ⟨bound β (1 - t), C0.le⟩) fun x y => by
    rw [Real.dist_eq, Real.dist_eq]; exact drift_lip h δ0 m x y).continuous

/-- **Existence of a solution** for every continuous path. -/
theorem solve (h : Cone β) (hγ : Falls β γ) (hb : ContinuousOn b (Icc 0 1)) :
    ∃ x, Solves β γ b x := by
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have lim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => climb β γ b n t) atTop
      (𝓝 (⨆ n, climb β γ b n t)) := fun t ht =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => climb_mono h hγ hb n t ht)
      ⟨b t + ∫ s in (0 : ℝ)..t, γ s, by rintro _ ⟨n, rfl⟩; exact climb_le h hγ hb n t ht⟩
  set x : ℝ → ℝ := fun t => ⨆ n, climb β γ b n t with hx
  have ne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by simp [ae_iff]
  have ptw : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) 1 →
      Tendsto (fun n => γ s * drift β s (climb β γ b n s)) atTop (𝓝 (γ s * drift β s (x s))) := by
    filter_upwards [ne] with s hs1 hs
    have s1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩
    exact (((drift_space h s1).tendsto _).comp (lim s (Ioc_subset_Icc_self hs))).const_mul _
  have bdd : ∀ n, ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) 1 →
      ‖γ s * drift β s (climb β γ b n s)‖ ≤ γ s := fun n => by
    filter_upwards [ne] with s hs1 hs
    have g0 := hγ.pos s (Ioc_subset_Icc_self hs)
    rw [norm_mul, Real.norm_of_nonneg g0, Real.norm_eq_abs]
    exact mul_le_of_le_one_right g0 (drift_abs h ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩ _)
  have meas : ∀ n, AEStronglyMeasurable (fun s => γ s * drift β s (climb β γ b n s))
      (volume.restrict (Ioc (0 : ℝ) 1)) := fun n =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (hγ.push h (climb_cont h hγ hb n) h0 h1)).1
  have ig := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hγ.int
  have iG : IntervalIntegrable (fun s => γ s * drift β s (x s)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have p' := (ae_restrict_iff' measurableSet_Ioc).2 ptw
    refine Integrable.mono' ig (aestronglyMeasurable_of_tendsto_ae atTop meas p') ?_
    filter_upwards [p', ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_Ioc).2 (bdd n)] with s a c
    exact le_of_tendsto a.norm (Eventually.of_forall c)
  have eq : ∀ t ∈ Icc (0 : ℝ) 1, x t = b t + ∫ s in (0 : ℝ)..t, γ s * drift β s (x s) := fun t ht => by
    have sub : Ioc (0 : ℝ) t ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ht.2
    have dct : Tendsto (fun n => ∫ s in (0 : ℝ)..t, γ s * drift β s (climb β γ b n s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, γ s * drift β s (x s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence γ
        (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_) (hγ.part h0 ht) ?_
      · rw [uIoc_of_le ht.1]; exact (meas n).mono_measure (Measure.restrict_mono sub le_rfl)
      · rw [uIoc_of_le ht.1]; filter_upwards [bdd n] with s hs hst using hs (sub hst)
      · rw [uIoc_of_le ht.1]; filter_upwards [ptw] with s hs hst using hs (sub hst)
    exact tendsto_nhds_unique ((lim t ht).comp (tendsto_add_atTop_nat 1)) (dct.const_add (b t))
  exact ⟨x, (hb.add (prim_cont iG)).congr eq, eq⟩

/-- **Every price has a falling rate.** -/
theorem falls (h : Cone β) : ∃ γ, Falls β γ := by
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have b0 := h.nonneg (left_mem_Icc.2 zero_le_one)
  have mono : MonotoneOn (fun t => -β t) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact h.anti.neg
  have i0 : IntervalIntegrable (deriv fun t => -β t) volume 0 1 := mono.intervalIntegrable_deriv
  set γ : ℝ → ℝ := fun t => |deriv (fun t => -β t) t| with hγ
  have iγ : IntervalIntegrable γ volume 0 1 := i0.abs
  -- on the open interval the derivative is nonnegative
  have nn : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = deriv (fun t => -β t) t := fun t ht => by
    refine abs_of_nonneg ?_
    have a := (mono.derivWithin_nonneg (x := t))
    rwa [derivWithin_of_mem_nhds (by rw [uIcc_of_le zero_le_one]; exact Icc_mem_nhds ht.1 ht.2)] at a
  -- up to a time before one the price is Lipschitz
  have part : ∀ s c : ℝ, 0 ≤ s → s ≤ c → c < 1 → ∫ r in s..c, γ r = β s - β c := fun s c hs hsc hc => by
    have c0 : 0 < 1 - c := by linarith
    have lip : LipschitzOnWith ⟨β 0 / (1 - c), by positivity⟩ (fun t => -β t) (uIcc s c) := by
      have key : ∀ x ∈ Icc s c, ∀ y ∈ Icc s c, x ≤ y → β x - β y ≤ β 0 / (1 - c) * (y - x) := by
        intro x hx y hy hxy
        rcases hxy.eq_or_lt with rfl | hlt
        · simp
        have x1 : x ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hx.1, by linarith [hx.2]⟩
        have y1 : y ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hy.1, by linarith [hy.2]⟩
        have a := h.conc.slope_anti_adjacent x1 h1 hlt (by linarith [hy.2] : y < 1)
        have d1 : 0 < y - x := by linarith
        have d2 : 0 < 1 - y := by linarith [hy.2]
        have a1 : -(β 0 / (1 - c)) ≤ (β 1 - β y) / (1 - y) := by
          rw [le_div_iff₀ d2]
          have q : β 0 ≤ β 0 / (1 - c) * (1 - c) := by rw [div_mul_cancel₀ _ c0.ne']
          have q2 : β 0 / (1 - c) * (1 - c) ≤ β 0 / (1 - c) * (1 - y) :=
            mul_le_mul_of_nonneg_left (by linarith [hy.2]) (by positivity)
          linarith [h.le_zero y1, h.last]
        have a2 := a1.trans a
        rw [le_div_iff₀ d1] at a2
        linarith
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [uIcc_of_le hsc] at hx hy
      have x1 : x ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hx.1, by linarith [hx.2]⟩
      have y1 : y ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hy.1, by linarith [hy.2]⟩
      rw [Real.dist_eq, Real.dist_eq, neg_sub_neg]
      change _ ≤ β 0 / (1 - c) * |x - y|
      rcases le_total x y with q | q
      · have := h.anti x1 y1 q
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith [key x hx y hy q]
      · have := h.anti y1 x1 q
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        exact key y hy x hx q
    have e := lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [neg_sub_neg] at e
    rw [← e]
    refine intervalIntegral.integral_congr_ae ?_
    have ne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ 0 := by simp [ae_iff]
    filter_upwards [ne] with r hr hrs
    rw [uIoc_of_le hsc] at hrs
    exact nn r ⟨hs.trans_lt hrs.1, hrs.2.trans_lt hc⟩
  refine ⟨γ, iγ, fun t _ => abs_nonneg _, fun t ht => ?_⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp
  have c1 : Tendsto (fun c => ∫ r in (0 : ℝ)..c, γ r) (𝓝[<] 1) (𝓝 (∫ r in (0 : ℝ)..1, γ r)) :=
    ((prim_cont iγ) 1 h1).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
  have c2 : Tendsto (fun c => β 0 - β c) (𝓝[<] 1) (𝓝 (β 0 - β 1)) :=
    ((h.cont 1 h1).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))).const_sub _
  have full : ∫ r in (0 : ℝ)..1, γ r = β 0 - β 1 := by
    refine tendsto_nhds_unique (c1.congr' ?_) c2
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with c hc using part 0 c le_rfl hc.1 hc.2
  have sub : ∀ {p q : ℝ}, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 → IntervalIntegrable γ volume p q :=
    fun hp hq => iγ.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
      (by rwa [uIcc_of_le zero_le_one]))
  have add := intervalIntegral.integral_add_adjacent_intervals
    (sub (left_mem_Icc.2 zero_le_one) ht) (sub ht h1)
  rw [full, part 0 t le_rfl ht.1 ht1] at add
  linarith

end GaussianRounds

#print axioms GaussianRounds.solve
#print axioms GaussianRounds.falls
