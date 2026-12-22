import RoundLaw
import AccessSamples

/-! Finitely many averages and tails decide whether a law is close to a given one in quadratic
Wasserstein distance. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology Interval ENNReal

noncomputable section

namespace GaussianRounds

/-- Tents with rational center and radius and small slopes, scaled to be Lipschitz. -/
def probeOf (i : ℚ × ℚ × ℕ) (x : ℝ) : ℝ :=
  min 1 (1 / ((i.2.2 : ℝ) + 1)) * tent i.1 i.2.1 (1 / ((i.2.2 : ℝ) + 1)) x

lemma probeOf_good (i : ℚ × ℚ × ℕ) : Lip 1 (probeOf i) ∧ (∀ x, 0 ≤ probeOf i x) ∧
    ∀ x, probeOf i x ≤ 1 := by
  have t0 : (0 : ℝ) < 1 / ((i.2.2 : ℝ) + 1) := by positivity
  exact ⟨tent_lip _ _ t0, fun x => mul_nonneg (le_min zero_le_one t0.le) (tent_nonneg _ _ _ _),
    fun x => mul_le_one₀ (min_le_left _ _) (tent_nonneg _ _ _ _) (tent_le_one _ _ _ _)⟩

/-- Moving the center and the radius moves a tent little. -/
lemma tent_move (m m' h h' : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    |tent m h τ x - tent m' h' τ x| ≤ (|m - m'| + |h - h'|) / τ := by
  refine (clamp_close _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hτ]
  refine div_le_div_of_nonneg_right ?_ hτ.le
  have e : h + τ - |x - m| - (h' + τ - |x - m'|) = (|x - m'| - |x - m|) + (h - h') := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
  congr 1; ring

/-- Countably many averages determine a law. -/
theorem probe_unique {κ κ' : Measure ℝ} [IsProbabilityMeasure κ] [IsProbabilityMeasure κ']
    (h : ∀ i, ∫ x, probeOf i x ∂κ = ∫ x, probeOf i x ∂κ') : κ = κ' := by
  have te : ∀ (m r : ℚ) (n : ℕ), ∫ x, tent m r (1 / ((n : ℝ) + 1)) x ∂κ =
      ∫ x, tent m r (1 / ((n : ℝ) + 1)) x ∂κ' := fun m r n => by
    have t0 : (0 : ℝ) < min 1 (1 / ((n : ℝ) + 1)) := lt_min one_pos (by positivity)
    have a := h (m, r, n)
    simp only [probeOf] at a
    rw [integral_const_mul, integral_const_mul] at a
    exact mul_left_cancel₀ t0.ne' a
  have real : ∀ (m r : ℝ) (n : ℕ), ∫ x, tent m r (1 / ((n : ℝ) + 1)) x ∂κ =
      ∫ x, tent m r (1 / ((n : ℝ) + 1)) x ∂κ' := fun m r n => by
    set τ : ℝ := 1 / ((n : ℝ) + 1)
    have t0 : 0 < τ := by positivity
    have near : ∀ η > 0, |∫ x, tent m r τ x ∂κ - ∫ x, tent m r τ x ∂κ'| ≤ η := fun η hη => by
      obtain ⟨m', hm1, hm2⟩ := exists_rat_btwn (show m < m + η * τ / 4 by
        have : 0 < η * τ / 4 := by positivity
        linarith)
      obtain ⟨r', hr1, hr2⟩ := exists_rat_btwn (show r < r + η * τ / 4 by
        have : 0 < η * τ / 4 := by positivity
        linarith)
      have cl : ∀ x, |tent m r τ x - tent m' r' τ x| ≤ η / 2 := fun x => by
        refine (tent_move m m' r r' t0 x).trans ?_
        rw [div_le_iff₀ t0, abs_sub_comm m, abs_sub_comm r, abs_of_pos (by linarith),
          abs_of_pos (by linarith)]
        linarith
      have one : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
          |∫ x, tent m r τ x ∂μ - ∫ x, tent m' r' τ x ∂μ| ≤ η / 2 := fun μ _ => by
        rw [← integral_sub (tent_int μ m r τ) (tent_int μ m' r' τ)]
        refine abs_integral_le_integral_abs.trans ((integral_mono
          ((tent_int μ m r τ).sub (tent_int μ m' r' τ)).abs (integrable_const (η / 2)) cl).trans ?_)
        simp
      have a := abs_le.1 (one κ)
      have b := abs_le.1 (one κ')
      have c := te m' r' n
      rw [abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have := le_of_forall_pos_le_add fun η hη => (near η hη).trans (zero_add η).ge
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have half : ∀ (μ μ' : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'],
      (∀ (m r : ℝ) (n : ℕ), ∫ x, tent m r (1 / ((n : ℝ) + 1)) x ∂μ =
        ∫ x, tent m r (1 / ((n : ℝ) + 1)) x ∂μ') →
      ∀ m r : ℝ, μ.real {x | |x - m| ≤ r} ≤ μ'.real {x | |x - m| ≤ r} := fun μ μ' _ _ he m r => by
    have b1 : ∀ n : ℕ, μ.real {x | |x - m| ≤ r} ≤ μ'.real {x | |x - m| ≤ r + 1 / ((n : ℝ) + 1)} := fun n => by
      have t0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine (ball_le_tent μ t0).trans ?_
      rw [he]
      exact tent_le_ball μ' t0
    have anti : Antitone fun n : ℕ => {x : ℝ | |x - m| ≤ r + 1 / ((n : ℝ) + 1)} := fun n k hnk x hx => by
      have : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
      have hx' : |x - m| ≤ r + 1 / ((k : ℝ) + 1) := hx
      exact hx'.trans (by linarith)
    have lim := tendsto_measure_iInter_atTop (μ := μ')
      (s := fun n : ℕ => {x : ℝ | |x - m| ≤ r + 1 / ((n : ℝ) + 1)})
      (fun n => (ball_set _ _).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
    have inter : ⋂ n : ℕ, {x : ℝ | |x - m| ≤ r + 1 / ((n : ℝ) + 1)} = {x | |x - m| ≤ r} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
      constructor
      · intro hx
        have := ge_of_tendsto' (tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) hx
        linarith
      · intro hx n
        have t0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [inter] at lim
    exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) b1
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  have s : {x : ℝ | |x - (a + b) / 2| ≤ (b - a) / 2} = Icc a b := by
    ext x
    rw [mem_ofPred_eq, abs_le, mem_Icc]
    constructor <;> rintro ⟨q1, q2⟩ <;> constructor <;> linarith
  have := le_antisymm (half κ κ' real ((a + b) / 2) ((b - a) / 2))
    (half κ' κ (fun m r n => (real m r n).symm) ((a + b) / 2) ((b - a) / 2))
  rw [s] at this
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 this

/-- A law on the line as a law of vectors with one coordinate. -/
def upright (μ : Measure ℝ) : Measure (Fin 1 → ℝ) := μ.map fun x _ => x

/-- The part of the second moment above the level `T`. -/
def spill (T : ℝ) (μ : Measure ℝ) : ℝ := ∫ x, {x | T < x ^ 2}.indicator (fun x => x ^ 2) x ∂μ

lemma spill_set (T : ℝ) : MeasurableSet {x : ℝ | T < x ^ 2} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- Second moments are truncated moments up to the spill. -/
lemma sq_cut {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Integrable (fun x => x ^ 2) μ) {T T' : ℝ}
    (hT : T' ≤ T) (h0 : 0 ≤ T) : ∫ x, x ^ 2 ∂μ - ∫ x, min (x ^ 2) T ∂μ ≤ spill T' μ ∧
      ∫ x, min (x ^ 2) T ∂μ ≤ ∫ x, x ^ 2 ∂μ ∧ Integrable (fun x => min (x ^ 2) T) μ := by
  have i : Integrable (fun x => min (x ^ 2) T) μ := by
    refine Integrable.mono' h (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) h0)]
    exact min_le_left _ _
  refine ⟨?_, integral_mono i h fun x => min_le_left _ _, i⟩
  rw [← integral_sub h i]
  refine integral_mono (h.sub i) (h.indicator (spill_set T')) fun x => ?_
  by_cases hx : x ∈ {x : ℝ | T' < x ^ 2}
  · rw [indicator_of_mem hx]
    have := le_min (sq_nonneg x) h0
    simp only; linarith
  · rw [indicator_of_notMem hx]
    have : x ^ 2 ≤ T' := not_lt.1 hx
    simp only
    rw [min_eq_left (this.trans hT), sub_self]

/-- **Finitely many averages and tails decide closeness.** For a law with a second moment, any levels
`T i` and an enumeration `e` of the tests, there is a `J` such that a law whose first `J + 1`
averages agree up to `1 / (J + 1)` and whose spill above `T i` is at most `1 / (i + 1)` for
`i ≤ J` is within `δ`. -/
theorem few_tests {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable (fun x => x ^ 2) ν)
    (T : ℕ → ℝ) {e : ℕ → ℚ × ℚ × ℕ} (he : Function.Surjective e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable (fun x => x ^ 2) μ →
      (∀ j ≤ J, |∫ x, probeOf (e j) x ∂μ - ∫ x, probeOf (e j) x ∂ν| ≤ 1 / ((J : ℝ) + 1)) →
      (∀ i ≤ J, spill (T i) μ ≤ 1 / ((i : ℝ) + 1)) →
      Access.W2 (upright μ) (upright ν) ≤ ENNReal.ofReal δ := by
  by_contra hc
  push Not at hc
  choose μ pμ sq av tl far using hc
  set κs : ℕ → ProbabilityMeasure ℝ := fun J => ⟨μ J, pμ J⟩
  have bd : ∀ J, Integrable (fun x => x ^ 2) (κs J : Measure ℝ) ∧
      ∫ x, x ^ 2 ∂(κs J : Measure ℝ) ≤ max (T 0) 0 + 1 := fun J => by
    refine ⟨sq J, ?_⟩
    change ∫ x, x ^ 2 ∂(μ J) ≤ _
    have := pμ J
    obtain ⟨a, -, i⟩ := sq_cut (sq J) (le_max_left (T 0) 0) (le_max_right (T 0) 0)
    have b := tl J 0 (Nat.zero_le _)
    have c : ∫ x, min (x ^ 2) (max (T 0) 0) ∂(μ J) ≤ max (T 0) 0 := by
      have := integral_mono i (integrable_const (max (T 0) 0)) fun x => min_le_right _ _
      simpa using this
    norm_num at b
    linarith
  obtain ⟨κ, U, hU, lim⟩ := weak_limit bd
  have one0 : Tendsto (fun J : ℕ => 1 / ((J : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have same : (κ : Measure ℝ) = ν := by
    refine probe_unique fun i => ?_
    obtain ⟨j, rfl⟩ := he i
    obtain ⟨g1, g2, g3⟩ := probeOf_good (e j)
    have a := lim_int lim g1.short.cont (C := 1) fun x => by rw [abs_of_nonneg (g2 x)]; exact g3 x
    have b : Tendsto (fun J => ∫ x, probeOf (e j) x ∂(κs J : Measure ℝ)) U
        (𝓝 (∫ x, probeOf (e j) x ∂ν)) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        ?_ one0)
      filter_upwards [hU (eventually_ge_atTop j)] with J hJ
      exact av J j hJ
    exact tendsto_nhds_unique a b
  -- second moments converge
  have moments : Tendsto (fun J => ∫ x, x ^ 2 ∂(κs J : Measure ℝ)) U (𝓝 (∫ x, x ^ 2 ∂ν)) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (show 0 < η / 4 by positivity)
    have cutν : Tendsto (fun t : ℕ => ∫ x, min (x ^ 2) (t : ℝ) ∂ν) atTop (𝓝 (∫ x, x ^ 2 ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => x ^ 2)
        (fun t => by fun_prop) hν (fun t => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
        exact min_le_left _ _
      · obtain ⟨t0, ht0⟩ := exists_nat_ge (x ^ 2)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop t0] with t ht
        have : (t0 : ℝ) ≤ t := by exact_mod_cast ht
        rw [min_eq_left (ht0.trans this)]
    obtain ⟨t0, ht0⟩ := exists_nat_ge (T i)
    obtain ⟨t, ht1, ht2⟩ := ((cutν.eventually (lt_mem_nhds
      (show ∫ x, x ^ 2 ∂ν - η / 4 < ∫ x, x ^ 2 ∂ν by linarith))).and (eventually_ge_atTop t0)).exists
    have Tt : T i ≤ t := ht0.trans (by exact_mod_cast ht2)
    have t00 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have mid := lim_int lim (f := fun x => min (x ^ 2) (t : ℝ)) (by fun_prop) (C := t) fun x => by
      rw [abs_of_nonneg (le_min (sq_nonneg _) t00)]; exact min_le_right _ _
    rw [same] at mid
    filter_upwards [hU (eventually_ge_atTop i), Metric.tendsto_nhds.1 mid (η / 4) (by positivity)]
      with J hJ hm
    have := pμ J
    obtain ⟨a1, a2, -⟩ := sq_cut (sq J) Tt t00
    obtain ⟨-, b2, -⟩ := sq_cut hν Tt t00
    have a3 := tl J i hJ
    rw [Real.dist_eq] at hm ⊢
    have hm' := abs_lt.1 hm
    change |∫ x, x ^ 2 ∂(μ J) - _| < η
    have m1 : -(η / 4) < ∫ x, min (x ^ 2) (t : ℝ) ∂(μ J) - ∫ x, min (x ^ 2) (t : ℝ) ∂ν := hm'.1
    have m2 : ∫ x, min (x ^ 2) (t : ℝ) ∂(μ J) - ∫ x, min (x ^ 2) (t : ℝ) ∂ν < η / 4 := hm'.2
    rw [abs_lt]
    constructor <;> linarith
  -- carry to vectors with one coordinate
  have cu : Continuous fun (x : ℝ) (_ : Fin 1) => x := by fun_prop
  have dot : ∀ x : ℝ, (fun _ : Fin 1 => x) ⬝ᵥ (fun _ : Fin 1 => x) = x ^ 2 := fun x => by
    simp [dotProduct, pow_two]
  have md : Measurable fun y : Fin 1 → ℝ => y ⬝ᵥ y := by unfold dotProduct; fun_prop
  have int : ∀ θ : Measure ℝ, Integrable (fun x => x ^ 2) θ → Integrable (fun y => y ⬝ᵥ y) (upright θ) :=
    fun θ hθ => by
      unfold upright
      rw [integrable_map_measure md.aestronglyMeasurable cu.measurable.aemeasurable]
      exact hθ.congr (Eventually.of_forall fun x => (dot x).symm)
  have val : ∀ θ : Measure ℝ, ∫ y, y ⬝ᵥ y ∂(upright θ) = ∫ x, x ^ 2 ∂θ := fun θ => by
    unfold upright
    rw [integral_map cu.measurable.aemeasurable md.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall dot)
  have limU := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous κs κ lim cu
  have fin := Access.W2_tendsto (l := (U : Filter ℕ)) limU (fun J => int (μ J) (sq J))
    (by have := int ν hν; rw [← same] at this; exact this)
    (by
      have e1 : ∀ J, ∫ y, y ⬝ᵥ y ∂(upright (μ J)) = ∫ x, x ^ 2 ∂(κs J : Measure ℝ) := fun J => val (μ J)
      have e2 : ∫ y, y ⬝ᵥ y ∂(upright (κ : Measure ℝ)) = ∫ x, x ^ 2 ∂ν := by rw [val, same]
      change Tendsto (fun J => ∫ y, y ⬝ᵥ y ∂(upright (μ J))) U (𝓝 (∫ y, y ⬝ᵥ y ∂(upright (κ : Measure ℝ))))
      rw [e2]; simp only [e1]; exact moments) hδ
  obtain ⟨J, hJ⟩ := fin.exists
  have hJ' : Access.W2 (upright (μ J)) (upright (κ : Measure ℝ)) ≤ ENNReal.ofReal δ := hJ
  rw [same] at hJ'
  exact absurd (far J) (not_lt.2 hJ')

end GaussianRounds

#print axioms GaussianRounds.few_tests
