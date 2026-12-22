import RoundFeed

/-! Two signs of nearly optimal value agree with high probability. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
  {W : Walk μ N d} {l : ℕ → ℝ} {S S' : Ω → ℝ} {w w' : ℕ → Ω → ℝ} [IsProbabilityMeasure μ]

/-- Loss of the sign at the end. -/
lemma end_loss (h : W.Sign S) (hl : ∀ k, 0 ≤ l k) :
    ∫ ω, (|W.path l 0 (W.pred S) N ω| - S ω * W.path l 0 (W.pred S) N ω) ∂μ ≤
      run l d (fun x => |x|) 0 N 0 - W.worth l S := by
  have a := reward_le (l := l) (y := 0) (pred_control (W := W) S) hl lip_abs.short
  rw [worth_eq h] at a
  linarith

lemma reward_pred (h : W.Sign S) : W.worth l S ≤ W.reward l (fun x => |x|) 0 (W.pred S) := by
  rw [worth_eq h]
  have : 0 ≤ ∫ ω, (|W.path l 0 (W.pred S) N ω| - S ω * W.path l 0 (W.pred S) N ω) ∂μ :=
    integral_nonneg fun ω => sign_loss h _ ω
  linarith

/-- Chebyshev-type bound for a nonnegative average. -/
lemma tail_le {F : Ω → ℝ} (hF : Integrable F μ) (h0 : ∀ ω, 0 ≤ F ω) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η < F ω} ≤ (∫ ω, F ω ∂μ) / η := by
  rw [le_div_iff₀ hη, mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h0) hF η)
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : η < F ω) => hω.le) hη.le

/-- Two controls of nearly optimal reward end close to each other. -/
theorem ends_close (hl : ∀ k, 0 ≤ l k) (hw : W.Control w) (hw' : W.Control w') {s c : ℝ → ℝ}
    (hF : Fine (run l d (fun x => |x|) 0 N) s c) {C G : ℝ} (hC : ∀ x, c x ≤ C)
    (hG : ∑ i ∈ Finset.range N, l i * d i ≤ G) {t : ℝ} (ht : 0 < t) :
    ∫ ω, |W.path l 0 w N ω - W.path l 0 w' N ω| ∂μ ≤ t * (2 * C * G ^ 2 + G) +
      ((run l d (fun x => |x|) 0 N 0 - W.reward l (fun x => |x|) 0 w) +
        (run l d (fun x => |x|) 0 N 0 - W.reward l (fun x => |x|) 0 w')) / t := by
  have a := twin (W := W) hl hw hw' lip_abs.short (fun x => abs_neg x) t
  set g := ∑ i ∈ Finset.range N, l i * (d i : ℝ)
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (d i).2
  have hC0 : 0 ≤ C := (hF.c0 0).trans (hC 0)
  have s0 : s 0 = 0 := by
    have h1 := hF.ders 0
    have h2 : HasDerivAt (fun x => run l d (fun x => |x|) 0 N (-x)) (-s 0) 0 := by
      have h3 : HasDerivAt (run l d (fun x => |x|) 0 N) (s 0) (-0) := by rwa [neg_zero]
      refine (h3.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv ?_
      ring
    simp only [run_even (l := l) (d := d) (f := fun x => |x|) (fun x => abs_neg x)] at h2
    have := h1.unique h2
    linarith
  have b := (abs_le.1 (hF.taylor hC 0 (t * g))).2
  rw [s0, mul_zero, sub_zero, zero_add] at b
  have e1 : C * (t * g) ^ 2 ≤ C * (t * G) ^ 2 := by gcongr
  have e2 : t ^ 2 * g ≤ t ^ 2 * G := by gcongr
  rw [← mul_le_mul_iff_of_pos_left ht, mul_add, mul_div_cancel₀ _ ht.ne']
  nlinarith

/-- **Uniqueness, quantitative.** If some feedback path that is as spread out as the walk is
nearly optimal, then nearly optimal signs agree with high probability. -/
theorem signs_agree (hl : ∀ k, 0 ≤ l k) (h : W.Sign S) (h' : W.Sign S') (hw : W.Control w)
    {s c : ℝ → ℝ} (hF : Fine (run l d (fun x => |x|) 0 N) s c) {C G e : ℝ} (hC : ∀ x, c x ≤ C)
    (hG : ∑ i ∈ Finset.range N, l i * d i ≤ G) (hs : Spread μ (W.path l 0 w N) 1)
    (e1 : run l d (fun x => |x|) 0 N 0 - W.reward l (fun x => |x|) 0 w ≤ e)
    (e2 : run l d (fun x => |x|) 0 N 0 - W.worth l S ≤ e)
    (e3 : run l d (fun x => |x|) 0 N 0 - W.worth l S' ≤ e) {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    μ.real {ω | S ω ≠ S' ω} ≤
      3 * η + 2 * (t * (2 * C * G ^ 2 + G) + 2 * e / t) / η + e / η := by
  have hp := pred_control (W := W) S
  have hp' := pred_control (W := W) S'
  set Z := W.path l 0 (W.pred S) N with hZd
  set Z' := W.path l 0 (W.pred S') N with hZd'
  set Y := W.path l 0 w N with hYd
  have iZ : Integrable Z μ := path_int hp le_rfl
  have iZ' : Integrable Z' μ := path_int hp' le_rfl
  have iY : Integrable Y μ := path_int hw le_rfl
  have r1 := reward_pred (l := l) h
  have r2 := reward_pred (l := l) h'
  have a1 := ends_close hl hp hp' hF hC hG ht
  have a2 := ends_close hl hp hw hF hC hG ht
  have a3 := end_loss (l := l) h hl
  have a4 := end_loss (l := l) h' hl
  set D := t * (2 * C * G ^ 2 + G)
  have b1 : ∫ ω, |Z ω - Z' ω| ∂μ ≤ D + 2 * e / t := a1.trans (by gcongr; linarith)
  have b2 : ∫ ω, |Z ω - Y ω| ∂μ ≤ D + 2 * e / t := a2.trans (by gcongr; linarith)
  have i3 : Integrable (fun ω => |Z ω| - S ω * Z ω) μ := iZ.abs.sub (sign_int h iZ)
  have i4 : Integrable (fun ω => |Z' ω| - S' ω * Z' ω) μ := iZ'.abs.sub (sign_int h' iZ')
  have t1 := tail_le (iZ.sub iZ').abs (fun ω => abs_nonneg _) hη
  have t2 := tail_le (iZ.sub iY).abs (fun ω => abs_nonneg _) hη
  have t3 := tail_le i3 (fun ω => sign_loss h _ ω) (by positivity : 0 < 2 * η)
  have t4 := tail_le i4 (fun ω => sign_loss h' _ ω) (by positivity : 0 < 2 * η)
  simp only [Pi.sub_apply] at t1 t2
  have t5 : μ.real {ω | |Y ω - 0| ≤ 3 * η} ≤ 3 * η := (hs 0 (3 * η)).trans (gau_box (by positivity))
  have sub : {ω | S ω ≠ S' ω} ⊆ {ω | |Y ω - 0| ≤ 3 * η} ∪ ({ω | η < |Z ω - Z' ω|} ∪
      ({ω | η < |Z ω - Y ω|} ∪ ({ω | 2 * η < |Z ω| - S ω * Z ω} ∪
        {ω | 2 * η < |Z' ω| - S' ω * Z' ω}))) := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt, sub_zero] at hc
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    have hω' : S ω ≠ S' ω := hω
    have k1 : 2 * η < |Z ω| := by
      have := abs_sub_abs_le_abs_sub (Y ω) (Z ω)
      rw [abs_sub_comm] at this
      linarith
    have k2 := abs_le.1 c2
    rcases abs_cases (Z ω) with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · have q3 : 0 < Z' ω := by linarith
      have q5 : S ω = 1 := by
        rcases h.val ω with a | a
        · exact a
        · rw [a, q1] at c4; linarith
      have q6 : S' ω = 1 := by
        rcases h'.val ω with a | a
        · exact a
        · rw [a, abs_of_pos q3] at c5; linarith
      exact hω' (q5.trans q6.symm)
    · have q3 : Z' ω < 0 := by linarith
      have q5 : S ω = -1 := by
        rcases h.val ω with a | a
        · rw [a, q1] at c4; linarith
        · exact a
      have q6 : S' ω = -1 := by
        rcases h'.val ω with a | a
        · rw [a, abs_of_neg q3] at c5; linarith
        · exact a
      exact hω' (q5.trans q6.symm)
  have fin := (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))))))
  have u1 : (∫ ω, |Z ω - Z' ω| ∂μ) / η ≤ (D + 2 * e / t) / η := by gcongr
  have u2 : (∫ ω, |Z ω - Y ω| ∂μ) / η ≤ (D + 2 * e / t) / η := by gcongr
  have u3 : (∫ ω, (|Z ω| - S ω * Z ω) ∂μ) / (2 * η) ≤ e / (2 * η) := by gcongr; linarith
  have u4 : (∫ ω, (|Z' ω| - S' ω * Z' ω) ∂μ) / (2 * η) ≤ e / (2 * η) := by gcongr; linarith
  have e5 : e / η = e / (2 * η) + e / (2 * η) := by field_simp; ring
  have e6 : 2 * (D + 2 * e / t) / η = (D + 2 * e / t) / η + (D + 2 * e / t) / η := by ring
  rw [e5, e6]
  linarith

/-- Mean squares of the predictions of two signs that mostly agree. -/
theorem Gam_close (h : W.Sign S) (h' : W.Sign S') (k : ℕ) :
    |W.Gam S k - W.Gam S' k| ≤ 4 * √(μ.real {ω | S ω ≠ S' ω}) := by
  have iD : Integrable (fun ω => S ω - S' ω) μ := h.int.sub h'.int
  have p1 := pred_i (W := W) S k
  have p2 := pred_i (W := W) S' k
  have ms : MeasurableSet {ω | S ω ≠ S' ω} := (measurableSet_eq_fun h.meas' h'.meas').compl
  -- the mean squared difference of the predictions
  have b1 : ∫ ω, (W.pred S k ω - W.pred S' k ω) ^ 2 ∂μ ≤ 4 * μ.real {ω | S ω ≠ S' ω} := by
    have hm := (pred_meas (W := W) S k).sub (pred_meas (W := W) S' k)
    have hb : ∀ ω, |(W.pred S k - W.pred S' k) ω| ≤ 2 := fun ω =>
      (abs_sub _ _).trans (by linarith [pred_le (W := W) S k ω, pred_le (W := W) S' k ω])
    have q1 := pred_test h hm hb
    have q2 := pred_test h' hm hb
    have hb' : ∀ {F : Ω → ℝ}, Integrable F μ →
        Integrable (fun ω => (W.pred S k - W.pred S' k) ω * F ω) μ := fun hF =>
      hF.bdd_mul (hm.mono (W.le k) le_rfl).aestronglyMeasurable (Eventually.of_forall hb)
    have e1 : ∫ ω, (W.pred S k ω - W.pred S' k ω) ^ 2 ∂μ =
        ∫ ω, (W.pred S k - W.pred S' k) ω * (S ω - S' ω) ∂μ := by
      have : ∀ ω, (W.pred S k - W.pred S' k) ω * (S ω - S' ω) =
        (W.pred S k - W.pred S' k) ω * S ω - (W.pred S k - W.pred S' k) ω * S' ω := fun ω => by ring
      simp only [this]
      rw [integral_sub (hb' h.int) (hb' h'.int), q1, q2, ← integral_sub (hb' p1) (hb' p2)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
    rw [e1, ← smul_eq_mul, ← integral_indicator_one ms, smul_eq_mul, ← integral_const_mul]
    refine integral_mono (hb' iD) (((integrable_const (1 : ℝ)).indicator ms).const_mul 4) fun ω => ?_
    by_cases hω : S ω = S' ω
    · have : ω ∉ {ω | S ω ≠ S' ω} := fun hc => hc hω
      simp only
      rw [indicator_of_notMem this, hω]; simp
    · have : ω ∈ {ω | S ω ≠ S' ω} := hω
      simp only
      rw [indicator_of_mem this]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have q3 : |S ω - S' ω| ≤ 2 := (abs_sub _ _).trans (by linarith [h.le ω, h'.le ω])
      simp only [Pi.one_apply, mul_one]
      calc _ ≤ 2 * 2 := mul_le_mul (hb ω) q3 (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
  have i2 : Integrable (fun ω => (W.pred S k ω - W.pred S' k ω) ^ 2) μ := by
    have := (pred_int (W := W) S k p2).const_mul 2
    refine (((pred_sq_i (W := W) S k).sub this).add (pred_sq_i (W := W) S' k)).congr
      (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  set q := μ.real {ω | S ω ≠ S' ω}
  have hq : 0 ≤ q := measureReal_nonneg
  have key : ∀ r > 0, |W.Gam S k - W.Gam S' k| ≤ r + 4 * q / r := by
    intro r hr
    unfold Gam
    rw [← integral_sub (pred_sq_i S k) (pred_sq_i S' k)]
    refine abs_integral_le_integral_abs.trans ?_
    have : ∫ ω, |W.pred S k ω ^ 2 - W.pred S' k ω ^ 2| ∂μ ≤
        ∫ ω, (r + 1 / r * (W.pred S k ω - W.pred S' k ω) ^ 2) ∂μ := by
      refine integral_mono ((pred_sq_i S k).sub (pred_sq_i S' k)).abs
        ((integrable_const r).add (i2.const_mul _)) fun ω => ?_
      simp only
      set a := W.pred S k ω - W.pred S' k ω
      have h1 : W.pred S k ω ^ 2 - W.pred S' k ω ^ 2 = a * (W.pred S k ω + W.pred S' k ω) := by
        simp only [a]; ring
      have h2 : |W.pred S k ω + W.pred S' k ω| ≤ 2 := (abs_add_le _ _).trans (by
        linarith [pred_le (W := W) S k ω, pred_le (W := W) S' k ω])
      rw [h1, abs_mul]
      have h3 : |a| * |W.pred S k ω + W.pred S' k ω| ≤ |a| * 2 :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 : r + 1 / r * a ^ 2 - |a| * 2 = (r - |a|) ^ 2 / r := by
        rw [← sq_abs a]; field_simp; ring
      have : 0 ≤ (r - |a|) ^ 2 / r := by positivity
      linarith
    refine this.trans ?_
    rw [integral_add (integrable_const r) (i2.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 1 / r)
    have e : 1 / r * (4 * q) = 4 * q / r := by ring
    linarith
  rcases hq.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun r hr => ?_
    have := key r hr
    rw [← h0] at this
    simpa using this
  · have hs := Real.sqrt_pos.2 h0
    have := key (2 * √q) (by positivity)
    have e : 4 * q / (2 * √q) = 2 * √q := by
      rw [div_eq_iff (by positivity)]
      nlinarith [Real.mul_self_sqrt hq]
    rw [e] at this
    linarith

end Walk

end GaussianRounds

#print axioms GaussianRounds.Walk.signs_agree
#print axioms GaussianRounds.Walk.Gam_close
