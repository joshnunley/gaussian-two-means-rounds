import RoundTrail
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Laws of feedback paths are tight and spread out, and both properties pass to weak limits. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

section trails
variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {p : ℕ → ℝ → ℝ} {N : ℕ}

/-- Second moment of a feedback path with bounded drift. -/
theorem trail_sq (hl : ∀ k, 0 ≤ l k) (hp : ∀ k, Measurable (p k)) (hb : ∀ k x, |p k x| ≤ 1)
    {B : ℝ} (hB : ∑ i ∈ Finset.range N, l i * d i ≤ B)
    (h1 : ∑ i ∈ Finset.range N, (d i : ℝ) ≤ 1) :
    Integrable (fun x => x ^ 2) (trail l d p N) ∧
      ∫ x, x ^ 2 ∂(trail l d p N) ≤ 2 * B ^ 2 + 2 := by
  set W := canon N d
  have hw := Walk.feed_control (W := W) (l := l) hp hb
  have hm : Measurable (W.feed l p N) := (Walk.feed_meas hp le_rfl).mono (W.le N) le_rfl
  obtain ⟨m2, -, e2⟩ := pos_sq W (k := N) le_rfl
  have B0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (d i).2) hB
  have near : ∀ ω, |W.feed l p N ω| ≤ B + |W.pos N ω| := fun ω => by
    rw [← Walk.feed_path (W := W) N ω, Walk.path_eq, zero_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) hB)
    have q : 0 ≤ l i * (d i : ℝ) := mul_nonneg (hl i) (NNReal.coe_nonneg _)
    rw [abs_mul, abs_of_nonneg q]
    exact mul_le_of_le_one_right q (hb i _)
  have pt : ∀ ω, W.feed l p N ω ^ 2 ≤ 2 * B ^ 2 + 2 * W.pos N ω ^ 2 := fun ω => by
    have a := pow_le_pow_left₀ (abs_nonneg _) (near ω) 2
    rw [sq_abs] at a
    nlinarith [sq_nonneg (B - |W.pos N ω|), sq_abs (W.pos N ω)]
  have i1 : Integrable (fun ω => 2 * B ^ 2 + 2 * W.pos N ω ^ 2) (space N d) :=
    (integrable_const _).add (m2.integrable_sq.const_mul 2)
  have i2 : Integrable (fun ω => W.feed l p N ω ^ 2) (space N d) :=
    i1.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pt ω)
  refine ⟨?_, ?_⟩
  · rw [← Walk.feed_map (W := W) hp le_rfl]
    exact (integrable_map_measure (by fun_prop) hm.aemeasurable).2 i2
  · rw [← Walk.feed_int (W := W) (F := fun x => x ^ 2) hp (by fun_prop)]
    refine (integral_mono i2 i1 pt).trans ?_
    rw [integral_add (integrable_const _) (m2.integrable_sq.const_mul 2), integral_const,
      integral_const_mul, e2, probReal_univ, one_smul]
    linarith

/-- Intervals are no more likely than centered intervals for the Gaussian law of the walk. -/
theorem trail_spread (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hp : ∀ k, Monotone (p k)) (m h : ℝ) :
    (trail l d p N).real {x | |x - m| ≤ h} ≤
      (gau (∑ i ∈ Finset.range N, d i)).real {x | |x| ≤ h} := by
  set W := canon N d
  have mp := fun k => (hp k).measurable
  have hm : Measurable (W.feed l p N) := (Walk.feed_meas mp le_rfl).mono (W.le N) le_rfl
  have a := Walk.feed_spread (W := W) (l := l) hl hd hp le_rfl m h
  rw [← Walk.feed_map (W := W) mp le_rfl, measureReal_def, Measure.map_apply hm
    (measurableSet_le (by fun_prop) measurable_const)]
  exact a

end trails

section limits
variable {ι : Type*} {U : Filter ι} [U.NeBot] {κs : ι → ProbabilityMeasure ℝ}
  {κ : ProbabilityMeasure ℝ}

/-- Averages of bounded continuous functions converge. -/
lemma lim_int (h : Tendsto κs U (𝓝 κ)) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun i => ∫ x, f x ∂(κs i : Measure ℝ)) U (𝓝 (∫ x, f x ∂(κ : Measure ℝ))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)

/-- One on the interval of radius `h` around `m`, zero outside the radius `h + τ`. -/
def tent (m h τ x : ℝ) : ℝ := max 0 (min 1 ((h + τ - |x - m|) / τ))

lemma tent_cont (m h τ : ℝ) : Continuous (tent m h τ) := by unfold tent; fun_prop

lemma tent_nonneg (m h τ x : ℝ) : 0 ≤ tent m h τ x := le_max_left _ _

lemma tent_le_one (m h τ x : ℝ) : tent m h τ x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma tent_abs (m h τ x : ℝ) : |tent m h τ x| ≤ 1 := by
  rw [abs_of_nonneg (tent_nonneg _ _ _ _)]; exact tent_le_one _ _ _ _

lemma tent_one {m h τ x : ℝ} (hτ : 0 < τ) (hx : |x - m| ≤ h) : tent m h τ x = 1 := by
  have : 1 ≤ (h + τ - |x - m|) / τ := by rw [le_div_iff₀ hτ]; linarith
  rw [tent, min_eq_left this, max_eq_right zero_le_one]

lemma tent_zero {m h τ x : ℝ} (hτ : 0 < τ) (hx : h + τ < |x - m|) : tent m h τ x = 0 := by
  have : (h + τ - |x - m|) / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
  rw [tent, max_eq_left ((min_le_right _ _).trans this)]

lemma ball_set (m h : ℝ) : MeasurableSet {x : ℝ | |x - m| ≤ h} :=
  measurableSet_le (by fun_prop) measurable_const

lemma tent_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (m h τ : ℝ) : Integrable (tent m h τ) μ :=
  Integrable.of_bound (tent_cont m h τ).measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun x => tent_abs m h τ x)

lemma ball_le_tent (μ : Measure ℝ) [IsProbabilityMeasure μ] {m h τ : ℝ} (hτ : 0 < τ) :
    μ.real {x | |x - m| ≤ h} ≤ ∫ x, tent m h τ x ∂μ := by
  rw [← integral_indicator_one (ball_set m h)]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator (ball_set m h)) (tent_int μ m h τ)
    fun x => ?_
  by_cases hx : x ∈ {x : ℝ | |x - m| ≤ h}
  · rw [indicator_of_mem hx, tent_one hτ hx]; exact le_rfl
  · rw [indicator_of_notMem hx]; exact tent_nonneg _ _ _ _

lemma tent_le_ball (μ : Measure ℝ) [IsProbabilityMeasure μ] {m h τ : ℝ} (hτ : 0 < τ) :
    ∫ x, tent m h τ x ∂μ ≤ μ.real {x | |x - m| ≤ h + τ} := by
  rw [← integral_indicator_one (ball_set m (h + τ))]
  refine integral_mono (tent_int μ m h τ)
    ((integrable_const (1 : ℝ)).indicator (ball_set m (h + τ))) fun x => ?_
  by_cases hx : x ∈ {x : ℝ | |x - m| ≤ h + τ}
  · rw [indicator_of_mem hx]; exact tent_le_one _ _ _ _
  · rw [indicator_of_notMem hx, tent_zero hτ (not_le.1 hx)]

/-- An upper bound for all intervals passes to the limit. -/
theorem ball_upper (h : Tendsto κs U (𝓝 κ)) {G : ℝ → ℝ} (hG : Continuous G)
    (hb : ∀ᶠ i in U, ∀ m r : ℝ, 0 ≤ r → (κs i : Measure ℝ).real {x | |x - m| ≤ r} ≤ G r) (m : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : (κ : Measure ℝ).real {x | |x - m| ≤ r} ≤ G r := by
  have a : ∀ τ > 0, (κ : Measure ℝ).real {x | |x - m| ≤ r} ≤ G (r + τ) := fun τ hτ => by
    refine (ball_le_tent _ hτ).trans (le_of_tendsto (lim_int h (tent_cont m r τ) (tent_abs m r τ)) ?_)
    filter_upwards [hb] with i hi
    exact (tent_le_ball _ hτ).trans (hi m (r + τ) (by linarith))
  have c : Tendsto (fun τ : ℝ => G (r + τ)) (𝓝[>] 0) (𝓝 (G r)) := by
    have : Continuous fun τ : ℝ => G (r + τ) := by fun_prop
    have := this.tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto c (eventually_nhdsWithin_of_forall fun τ hτ => a τ hτ)

/-- A lower bound for one interval passes to the limit on every larger one. -/
theorem ball_lower (h : Tendsto κs U (𝓝 κ)) {m r a τ : ℝ} (hτ : 0 < τ)
    (hb : ∀ᶠ i in U, a ≤ (κs i : Measure ℝ).real {x | |x - m| ≤ r}) :
    a ≤ (κ : Measure ℝ).real {x | |x - m| ≤ r + τ} := by
  refine le_trans (ge_of_tendsto (lim_int h (tent_cont m r τ) (tent_abs m r τ)) ?_)
    (tent_le_ball _ hτ)
  filter_upwards [hb] with i hi
  exact hi.trans (ball_le_tent _ hτ)

/-- A bound on second moments passes to the limit. -/
theorem sq_upper (h : Tendsto κs U (𝓝 κ)) {C : ℝ}
    (hb : ∀ᶠ i in U, Integrable (fun x => x ^ 2) (κs i : Measure ℝ) ∧
      ∫ x, x ^ 2 ∂(κs i : Measure ℝ) ≤ C) :
    Integrable (fun x => x ^ 2) (κ : Measure ℝ) ∧ ∫ x, x ^ 2 ∂(κ : Measure ℝ) ≤ C := by
  have cut : ∀ T : ℕ, ∫ x, min (x ^ 2) (T : ℝ) ∂(κ : Measure ℝ) ≤ C := fun T => by
    have hbd : ∀ x : ℝ, |min (x ^ 2) (T : ℝ)| ≤ T := fun x => by
      rw [abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]; exact min_le_right _ _
    refine le_of_tendsto (lim_int h (f := fun x => min (x ^ 2) (T : ℝ)) (by fun_prop) hbd) ?_
    filter_upwards [hb] with i hi
    refine le_trans (integral_mono (Integrable.of_bound (by fun_prop) (T : ℝ)
      (Eventually.of_forall hbd)) hi.1 fun x => min_le_left _ _) hi.2
  have ptw : ∀ x : ℝ, Tendsto (fun T : ℕ => min (x ^ 2) (T : ℝ)) atTop (𝓝 (x ^ 2)) := fun x => by
    obtain ⟨T0, hT0⟩ := exists_nat_ge (x ^ 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop T0] with T hT
    exact (min_eq_left (hT0.trans (by exact_mod_cast hT))).symm
  have C0 : 0 ≤ C := (integral_nonneg fun x => le_min (sq_nonneg _) (Nat.cast_nonneg 0)).trans (cut 0)
  have key : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(κ : Measure ℝ) ≤ ENNReal.ofReal C := by
    have fat : ∫⁻ x, liminf (fun T : ℕ => ENNReal.ofReal (min (x ^ 2) (T : ℝ))) atTop
        ∂(κ : Measure ℝ) ≤ liminf (fun T : ℕ => ∫⁻ x, ENNReal.ofReal (min (x ^ 2) (T : ℝ))
          ∂(κ : Measure ℝ)) atTop := lintegral_liminf_le fun T => by fun_prop
    have e : ∀ x : ℝ, liminf (fun T : ℕ => ENNReal.ofReal (min (x ^ 2) (T : ℝ))) atTop =
        ENNReal.ofReal (x ^ 2) := fun x =>
      ((ENNReal.continuous_ofReal.tendsto _).comp (ptw x)).liminf_eq
    simp only [e] at fat
    refine fat.trans (liminf_le_of_le (by isBoundedDefault) fun b hb' => ?_)
    obtain ⟨T, hT⟩ := hb'.exists
    refine hT.trans ?_
    have hbd : ∀ x : ℝ, |min (x ^ 2) (T : ℝ)| ≤ T := fun x => by
      rw [abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]; exact min_le_right _ _
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (by fun_prop) (T : ℝ)
      (Eventually.of_forall hbd)) (Eventually.of_forall fun x => le_min (sq_nonneg _)
        (Nat.cast_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (cut T)
  have i : Integrable (fun x : ℝ => x ^ 2) (κ : Measure ℝ) :=
    ⟨by fun_prop, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
      exact key.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun x => sq_nonneg _)] at key
  exact (ENNReal.ofReal_le_ofReal_iff C0).1 key

end limits

/-- **Weak limits exist** for laws with bounded second moments. -/
theorem weak_limit {κs : ℕ → ProbabilityMeasure ℝ} {C : ℝ}
    (hb : ∀ i, Integrable (fun x => x ^ 2) (κs i : Measure ℝ) ∧ ∫ x, x ^ 2 ∂(κs i : Measure ℝ) ≤ C) :
    ∃ (κ : ProbabilityMeasure ℝ) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      Tendsto κs U (𝓝 κ) := by
  have C0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans (hb 0).2
  have tight : IsTightMeasureSet {x : Measure ℝ | ∃ μ ∈ range κs, (μ : Measure ℝ) = x} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with rfl | ht
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    have e0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
    set T := √(C / ε.toReal) + 1
    have T0 : 0 < T := by positivity
    have hT : C / ε.toReal ≤ T ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ C / ε.toReal by positivity)
      nlinarith [Real.sqrt_nonneg (C / ε.toReal)]
    refine ⟨Icc (-T) T, isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have a := mul_meas_ge_le_integral_of_nonneg (μ := (κs i : Measure ℝ))
      (Eventually.of_forall fun x : ℝ => sq_nonneg x) (hb i).1 (T ^ 2)
    have b : (κs i : Measure ℝ).real (Icc (-T) T)ᶜ ≤ ε.toReal := by
      refine (measureReal_mono (s₂ := {x : ℝ | T ^ 2 ≤ x ^ 2}) fun x hx => ?_).trans ?_
      · rw [mem_compl_iff, mem_Icc, ← abs_le, not_le] at hx
        rw [mem_ofPred_eq, ← sq_abs x]
        exact pow_le_pow_left₀ T0.le hx.le 2
      · have c : T ^ 2 * (κs i : Measure ℝ).real {x : ℝ | T ^ 2 ≤ x ^ 2} ≤ T ^ 2 * ε.toReal := by
          refine (a.trans (hb i).2).trans ?_
          rwa [div_le_iff₀ e0] at hT
        exact le_of_mul_le_mul_left c (by positivity)
    rw [measureReal_def] at b
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).1 b
  have comp := isCompact_closure_of_isTightMeasureSet tight
  obtain ⟨κ, -, hκ⟩ := comp.exists_mapClusterPt (f := atTop) (u := κs) (by
    rw [le_principal_iff, mem_map]
    exact univ_mem' fun i => subset_closure (mem_range_self i))
  obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.1 hκ
  exact ⟨κ, U, hU, h⟩

end GaussianRounds

#print axioms GaussianRounds.trail_sq
#print axioms GaussianRounds.trail_spread
#print axioms GaussianRounds.ball_upper
#print axioms GaussianRounds.weak_limit
