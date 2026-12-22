import RoundTouch

/-! The contact identity. An optimal reciprocal price saturates the constraint at every time, given
the shape of the excess on intervals where the slope is constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R γ : ℝ → ℝ} {u : ℝ}

/-- Shape of the excess where the slope of the reciprocal price is constant. For a positive slope it
increases, then decreases, then increases. Before the slope becomes positive it lies below its
chords from zero. -/
structure Shape (u : ℝ) (R γ : ℝ → ℝ) : Prop where
  bend : ∀ a b m, 0 ≤ a → a < b → b ≤ 1 → 0 < m → (∀ s ∈ Ioo a b, γ s = m) → ∃ s1 s2,
    a ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ b ∧ MonotoneOn (excess u R) (Ioo a s1) ∧
      AntitoneOn (excess u R) (Ioo s1 s2) ∧ MonotoneOn (excess u R) (Ioo s2 b)
  flat : ∀ b, 0 < b → b ≤ 1 → (∀ s ∈ Ioo 0 b, γ s = 0) → ∀ s r, 0 < s → s < r → r < b →
    r * excess u R s ≤ s * excess u R r

lemma rest_drop (h : Best u R) {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hc : ∀ x ∈ Ioo s t, c ≤ excess u R x) : c * (t - s) ≤ rest u R s - rest u R t := by
  have ms : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
  have mt : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  rw [rest_sub h ms mt]
  have := intervalIntegral.integral_mono_on_of_le_Ioo hst (f := fun _ => c) (μ := volume)
    (by simp) (excess_int h ms mt) hc
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

lemma rest_rise (h : Best u R) {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hc : ∀ x ∈ Ioo s t, excess u R x ≤ c) : rest u R s - rest u R t ≤ c * (t - s) := by
  have ms : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
  have mt : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  rw [rest_sub h ms mt]
  have := intervalIntegral.integral_mono_on_of_le_Ioo hst (g := fun _ => c) (μ := volume)
    (excess_int h ms mt) (by simp) hc
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- The excess vanishes at interior times without accumulated excess. -/
lemma excess_touch (h : Best u R) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (h0 : rest u R q ≤ 0) :
    excess u R q = 0 := by
  have hc : ContinuousAt (pay u R) q := (pay_cont h).continuousAt (Icc_mem_nhds hq.1 hq.2)
  refine le_antisymm (not_lt.1 fun hp => ?_) (not_lt.1 fun hn => ?_)
  · obtain ⟨r, hr, hd⟩ := Metric.continuousAt_iff.1 hc (excess u R q / 2) (by positivity)
    set t := q + min (r / 2) ((1 - q) / 2)
    have hm : 0 < min (r / 2) ((1 - q) / 2) := lt_min (by positivity) (by linarith [hq.2])
    have m1 := min_le_left (r / 2) ((1 - q) / 2)
    have m2 := min_le_right (r / 2) ((1 - q) / 2)
    have t1 : t < 1 := by simp only [t]; linarith [hq.2]
    have a := rest_drop h hq.1.le (by simp only [t]; linarith : q ≤ t) t1.le
      (c := excess u R q / 2) fun x hx => by
        have b := hd (x := x) (by
          rw [Real.dist_eq, abs_of_pos (by linarith [hx.1])]
          simp only [t] at hx; linarith [hx.2])
        rw [Real.dist_eq] at b
        have c := Gamma_mono h.1.toCone ⟨hq.1.le, hq.2⟩ ⟨by linarith [hx.1, hq.1], hx.2.trans t1⟩ hx.1.le
        have d := (abs_lt.1 b).2
        unfold excess at d ⊢; linarith
    have b := rest_nonneg h ⟨by simp only [t]; linarith [hq.1], t1.le⟩
    have c : 0 < excess u R q / 2 * (t - q) := mul_pos (by positivity) (by simp only [t]; linarith)
    linarith
  · obtain ⟨r, hr, hd⟩ := Metric.continuousAt_iff.1 hc (-excess u R q / 2) (by linarith)
    set t := q - min (r / 2) (q / 2)
    have hm : 0 < min (r / 2) (q / 2) := lt_min (by positivity) (by linarith [hq.1])
    have m1 := min_le_left (r / 2) (q / 2)
    have m2 := min_le_right (r / 2) (q / 2)
    have t0 : 0 < t := by simp only [t]; linarith [hq.1]
    have a := rest_rise h t0.le (by simp only [t]; linarith : t ≤ q) hq.2.le
      (c := excess u R q / 2) fun x hx => by
        have b := hd (x := x) (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hx.2])]
          simp only [t] at hx; linarith [hx.1])
        rw [Real.dist_eq] at b
        have c := Gamma_mono h.1.toCone ⟨by linarith [hx.1], hx.2.trans hq.2⟩ ⟨hq.1.le, hq.2⟩ hx.2.le
        have d := (abs_lt.1 b).1
        unfold excess at d ⊢; linarith
    have b := rest_nonneg h ⟨t0.le, by simp only [t]; linarith [hq.2]⟩
    have c : excess u R q / 2 * (q - t) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by simp only [t]; linarith)
    linarith

/-- A final interval of constant slope forces a positive end value. -/
lemma end_pos (h : Best u R) (hu : 0 < u)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) {a m : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hm : ∀ s ∈ Ioo a 1, γ s = m) : 0 < R 1 := by
  refine h.1.last.lt_of_ne fun h0 => ?_
  have R' : ∀ t ∈ Ioo a 1, R t = m * (1 - t) := fun t ht => by
    rw [e t ⟨ha.trans ht.1.le, ht.2.le⟩, tail, ← h0, zero_add]
    have : ∫ s in t..1, γ s = ∫ _ in t..1, m := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs hs'
      rw [uIoc_of_le ht.2.le] at hs'
      exact hm s ⟨ht.1.trans hs'.1, hs'.2.lt_of_ne hs⟩
    rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hm0 : 0 < m := by
    have a1 : (a + 1) / 2 ∈ Ioo a 1 := ⟨by linarith, by linarith⟩
    have := h.1.pos _ ⟨by linarith, a1.2⟩
    rw [R' _ a1] at this
    exact (mul_pos_iff_of_pos_right (by linarith)).1 this
  have i := (pay_sub h ⟨ha, ha1.le⟩ (right_mem_Icc.2 zero_le_one)).2
  have j : IntervalIntegrable (fun t => (t - 1)⁻¹) volume a 1 := by
    refine (i.const_mul (m ^ 2 / u ^ 2)).mono_fun (by fun_prop) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht ht'
    rw [uIoc_of_le ha1.le] at ht'
    have t1 : t < 1 := ht'.2.lt_of_ne ht
    rw [R' t ⟨ht'.1, t1⟩]
    have p : 0 < 1 - t := by linarith
    have e1 : m ^ 2 / u ^ 2 * (u ^ 2 / (m * (1 - t)) ^ 2) = ((1 - t) ^ 2)⁻¹ := by field_simp
    have e2 : (t - 1)⁻¹ = -(1 - t)⁻¹ := by rw [← inv_neg]; congr 1; ring
    rw [e1, e2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [mul_nonneg p.le (ha.trans ht'.1.le)]
  rcases (intervalIntegrable_sub_inv_iff (c := 1)).1 j with q | q
  · linarith
  · exact q right_mem_uIcc

/-- **Contact at every time.** -/
theorem contact (h : Best u R) (hu : 0 < u) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t) (hs : Shape u R γ) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 1) : Gamma R t = pay u R t := by
  suffices excess u R t = 0 by unfold excess at this; linarith
  rcases h0.eq_or_lt with rfl | h0
  · unfold excess; rw [Gamma_zero h.1.toCone, pay_zero, sub_zero]
  set E := {s | s ∈ Ioo (0 : ℝ) 1 ∧ γ s = γ t} with hE
  have tE : t ∈ E := ⟨⟨h0, h1⟩, rfl⟩
  have bb : BddBelow E := ⟨0, fun s hs => hs.1.1.le⟩
  have ba : BddAbove E := ⟨1, fun s hs => hs.1.2.le⟩
  set a := sInf E
  set b := sSup E
  have at' : a ≤ t := csInf_le bb tE
  have tb : t ≤ b := le_csSup ba tE
  have a0 : 0 ≤ a := le_csInf ⟨t, tE⟩ fun s hs => hs.1.1.le
  have b1 : b ≤ 1 := csSup_le ⟨t, tE⟩ fun s hs => hs.1.2.le
  have up : ∀ s, a < s → s < 1 → γ t ≤ γ s := fun s hs hs1 => by
    obtain ⟨x, hx, hxs⟩ := exists_lt_of_csInf_lt ⟨t, tE⟩ hs
    rw [← hx.2]; exact hγ.mono hx.1 ⟨hx.1.1.trans hxs, hs1⟩ hxs.le
  have dn : ∀ s, s < b → 0 < s → γ s ≤ γ t := fun s hs hs0 => by
    obtain ⟨x, hx, hxs⟩ := exists_lt_of_lt_csSup ⟨t, tE⟩ hs
    rw [← hx.2]; exact hγ.mono ⟨hs0, hxs.trans hx.1.2⟩ hx.1 hxs.le
  have cs : ∀ s ∈ Ioo a b, γ s = γ t := fun s hs =>
    le_antisymm (dn s hs.2 (a0.trans_lt hs.1)) (up s hs.1 (hs.2.trans_le b1))
  have γ0 : 0 ≤ γ t := hγ.nonneg t ⟨h0, h1⟩
  have near : ∀ q, 0 ≤ q → q < 1 → (∀ ε > 0, ∃ s' ∈ Ioo q 1, s' ≤ q + ε ∧ rest u R s' ≤ 2 * ε) →
      rest u R q ≤ 0 := fun q q0 q1 hq => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s', m, l1, l2⟩ := hq (ε / 3) (by positivity)
    have := rest_rise h q0 m.1.le m.2.le (c := 1) fun x hx =>
      (abs_le.1 (excess_le h (q0.trans hx.1.le) (hx.2.trans m.2))).2
    linarith
  have ra : (0 < a ∨ 0 < γ t) → rest u R a ≤ 0 := fun hor => by
    refine near a a0 (at'.trans_lt h1) fun ε hε => ?_
    have m1 := min_le_left (ε / 2) ((1 - a) / 2)
    have m2 := min_le_right (ε / 2) ((1 - a) / 2)
    have mp : 0 < min (ε / 2) ((1 - a) / 2) := lt_min (by positivity) (by linarith)
    set s' := a + min (ε / 2) ((1 - a) / 2)
    have s'1 : s' < 1 := by simp only [s']; linarith
    have as' : a < s' := by simp only [s']; linarith
    refine ⟨s', ⟨as', s'1⟩, by simp only [s']; linarith, ?_⟩
    rcases a0.eq_or_lt with ha | ha
    · have g0 : 0 < γ t := hor.resolve_left (by rw [← ha]; exact lt_irrefl _)
      have := rest_small h hγ e (s := 0) (s' := s') (p := 0) le_rfl (by linarith) s'1 le_rfl
        (g0.trans_le (up s' as' s'1)) (fun r hr => by simp at hr)
      simp only [s'] at this ⊢; linarith
    · set s := a - min (ε / 2) (a / 2)
      have n1 := min_le_left (ε / 2) (a / 2)
      have n2 := min_le_right (ε / 2) (a / 2)
      have np : 0 < min (ε / 2) (a / 2) := lt_min (by positivity) (by linarith)
      have s0 : 0 < s := by simp only [s]; linarith
      have sa : s < a := by simp only [s]; linarith
      have ms : s ∈ Ioo (0 : ℝ) 1 := ⟨s0, by linarith⟩
      have lt : γ s < γ t := (dn s (by linarith) s0).lt_of_ne fun hc =>
        absurd (csInf_le bb (⟨ms, hc⟩ : s ∈ E)) (not_le.2 sa)
      have := rest_small h hγ e (s := s) (s' := s') (p := γ s) s0.le (by linarith) s'1
        (hγ.nonneg s ms) (lt.trans_le (up s' as' s'1)) fun r hr =>
          hγ.mono ⟨hr.1, hr.2.trans ms.2⟩ ms hr.2.le
      simp only [s', s] at this ⊢; linarith
  have rb : rest u R b ≤ 0 := by
    rcases b1.eq_or_lt with hb | hb
    · rw [hb]; simp [rest]
    · refine near b (a0.trans (at'.trans tb)) hb fun ε hε => ?_
      have m1 := min_le_left (ε / 2) ((1 - b) / 2)
      have m2 := min_le_right (ε / 2) ((1 - b) / 2)
      have mp : 0 < min (ε / 2) ((1 - b) / 2) := lt_min (by positivity) (by linarith)
      set s' := b + min (ε / 2) ((1 - b) / 2)
      have s'1 : s' < 1 := by simp only [s']; linarith
      have bs' : b < s' := by simp only [s']; linarith
      have ms' : s' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, s'1⟩
      refine ⟨s', ⟨bs', s'1⟩, by simp only [s']; linarith, ?_⟩
      have lt : γ t < γ s' := (up s' (by linarith) s'1).lt_of_ne fun hc =>
        absurd (le_csSup ba (⟨ms', hc.symm⟩ : s' ∈ E)) (not_le.2 bs')
      have := rest_small h hγ e (s := b) (s' := s') (p := γ t) (by linarith) bs' s'1 γ0 lt
        fun r hr => dn r hr.2 hr.1
      simp only [s'] at this ⊢; linarith
  rcases at'.eq_or_lt with ha | hat
  · refine excess_touch h ⟨h0, h1⟩ ?_
    have := ra (Or.inl (by rw [ha]; exact h0))
    rwa [ha] at this
  rcases tb.eq_or_lt with hb | htb
  · refine excess_touch h ⟨h0, h1⟩ ?_
    rwa [← hb] at rb
  have hab : a < b := hat.trans htb
  have ma : a ∈ Icc (0 : ℝ) 1 := ⟨a0, by linarith⟩
  have mb : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, b1⟩
  -- one-sided bounds of the excess on the interval
  have lower : ∀ s ∈ Ioo a b, pay u R a - pay u R s ≤ excess u R s := fun s hs => by
    have s1 : s < 1 := hs.2.trans_le b1
    rcases a0.eq_or_lt with ha | ha
    · have := (Gamma_mem h.1.toCone (a0.trans hs.1.le) s1).1
      rw [← ha, pay_zero]; unfold excess; linarith
    · have c := excess_touch h ⟨ha, by linarith⟩ (ra (Or.inl ha))
      have d := Gamma_mono h.1.toCone ⟨a0, by linarith⟩ ⟨a0.trans hs.1.le, s1⟩ hs.1.le
      unfold excess at c ⊢; linarith
  have upper : ∀ s ∈ Ioo a b, excess u R s ≤ pay u R b - pay u R s := fun s hs => by
    have s0 : 0 ≤ s := a0.trans hs.1.le
    have s1 : s < 1 := hs.2.trans_le b1
    rcases b1.eq_or_lt with hb | hb
    · have c := end_pos h hu e a0 (by linarith) (m := γ t) (by rw [← hb]; exact cs)
      have d := test_eq h hγ e zero_wedge hγ h.1.last le_rfl (add_zero _) fun r _ => zero_add _
      simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at d
      have f := (mul_eq_zero.1 d).resolve_left c.ne'
      have := (Gamma_mem h.1.toCone s0 s1).2
      rw [hb]; unfold excess; linarith
    · have c := excess_touch h ⟨by linarith, hb⟩ rb
      have d := Gamma_mono h.1.toCone ⟨s0, s1⟩ ⟨by linarith, hb⟩ hs.2.le
      unfold excess at c ⊢; linarith
  have la : Tendsto (fun r => pay u R a - pay u R r) (𝓝[>] a) (𝓝 0) := by
    have : ContinuousWithinAt (pay u R) (Ioi a) a :=
      ((pay_cont h) a ma).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT hab) fun x hx => ⟨a0.trans hx.1.le, hx.2.le.trans b1⟩)
    simpa using this.tendsto.const_sub (pay u R a)
  have lb : Tendsto (fun r => pay u R b - pay u R r) (𝓝[<] b) (𝓝 0) := by
    have : ContinuousWithinAt (pay u R) (Iio b) b :=
      ((pay_cont h) b mb).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT hab) fun x hx => ⟨a0.trans hx.1.le, hx.2.le.trans b1⟩)
    simpa using this.tendsto.const_sub (pay u R b)
  refine excess_touch h ⟨h0, h1⟩ ?_
  rcases γ0.eq_or_lt with hm | hm
  · -- zero slope from time zero
    have az : a = 0 := by
      refine le_antisymm (not_lt.1 fun ha => ?_) a0
      have m2 : a / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
      have g1 := dn (a / 2) (by linarith) m2.1
      have g2 := hγ.nonneg _ m2
      exact absurd (csInf_le bb (⟨m2, by linarith⟩ : a / 2 ∈ E)) (not_le.2 (by linarith))
    have cv := hs.flat b (by linarith) b1 fun s hs' => by
      rw [cs s ⟨by rw [az]; exact hs'.1, hs'.2⟩, ← hm]
    have np : ∀ s ∈ Ioo a b, excess u R s ≤ 0 := fun s hs' => by
      have s0 : 0 < s := a0.trans_lt hs'.1
      refine ge_of_tendsto lb ?_
      filter_upwards [Ioo_mem_nhdsLT hs'.2] with r hr
      have r0 : 0 < r := s0.trans hr.1
      have c : excess u R s ≤ s / r * excess u R r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ r0, mul_comm]
        exact cv s r s0 hr.1 hr.2
      have d := upper r ⟨hs'.1.trans hr.1, hr.2⟩
      have f : 0 ≤ pay u R b - pay u R r :=
        sub_nonneg.2 (pay_mono h ⟨r0.le, hr.2.le.trans b1⟩ mb hr.2.le)
      have g : s / r ≤ 1 := (div_le_one r0).2 hr.1.le
      calc _ ≤ s / r * excess u R r := c
        _ ≤ s / r * (pay u R b - pay u R r) := mul_le_mul_of_nonneg_left d (by positivity)
        _ ≤ 1 * (pay u R b - pay u R r) := mul_le_mul_of_nonneg_right g f
        _ = _ := one_mul _
    have := rest_rise h h0.le htb.le b1 (c := 0) fun x hx => np x ⟨hat.trans hx.1, hx.2⟩
    linarith
  · obtain ⟨s1, s2, h1s, h12, h2s, up1, dn2, up3⟩ := hs.bend a b _ a0 hab b1 hm cs
    have ra' := ra (Or.inr hm)
    have n1 : ∀ s ∈ Ioo a s1, 0 ≤ excess u R s := fun s hs' => by
      refine le_of_tendsto la ?_
      filter_upwards [Ioo_mem_nhdsGT hs'.1] with r hr
      exact (lower r ⟨hr.1, by linarith [hr.2, hs'.2]⟩).trans
        (up1 ⟨hr.1, hr.2.trans hs'.2⟩ hs' hr.2.le)
    have n3 : ∀ s ∈ Ioo s2 b, excess u R s ≤ 0 := fun s hs' => by
      refine ge_of_tendsto lb ?_
      filter_upwards [Ioo_mem_nhdsLT hs'.2] with r hr
      exact (up3 hs' ⟨hs'.1.trans hr.1, hr.2⟩ hr.1.le).trans
        (upper r ⟨by linarith [hr.1, hs'.1], hr.2⟩)
    have z1 : ∀ s, a ≤ s → s ≤ s1 → rest u R s ≤ 0 := fun s h3 h4 => by
      have := rest_drop h a0 h3 (by linarith) (c := 0) fun x hx => n1 x ⟨hx.1, hx.2.trans_le h4⟩
      linarith
    have z3 : ∀ s, s2 ≤ s → s ≤ b → rest u R s ≤ 0 := fun s h3 h4 => by
      have := rest_rise h (by linarith) h4 b1 (c := 0) fun x hx => n3 x ⟨h3.trans_lt hx.1, hx.2⟩
      linarith
    rcases le_total t s1 with h3 | h3
    · exact z1 t hat.le h3
    rcases le_total s2 t with h4 | h4
    · exact z3 t h4 htb.le
    rcases h3.eq_or_lt with h3 | h3
    · exact z1 t hat.le h3.symm.le
    rcases h4.eq_or_lt with h4 | h4
    · exact z3 t h4.symm.le htb.le
    rcases le_total 0 (excess u R t) with h5 | h5
    · have := rest_drop h (by linarith) h3.le h1.le (c := 0) fun x hx =>
        h5.trans (dn2 ⟨hx.1, hx.2.trans h4⟩ ⟨h3, h4⟩ hx.2.le)
      linarith [z1 s1 h1s le_rfl]
    · have := rest_rise h h0.le h4.le (by linarith) (c := 0) fun x hx =>
        (dn2 ⟨h3, h4⟩ ⟨h3.trans hx.1, hx.2⟩ hx.1.le).trans h5
      linarith [z3 s2 le_rfl h2s]

end GaussianRounds

#print axioms GaussianRounds.contact
