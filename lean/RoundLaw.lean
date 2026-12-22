import RoundGather
import RoundFloor

/-! The limiting law of the projections on near optimal directions: existence, density bound,
symmetry and support. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

open Access.Exposure

variable {R : ℝ → ℝ} {u : ℝ}

/-- Largest value of the standard Gaussian density. -/
def crest : ℝ := (√(2 * Real.pi))⁻¹

lemma crest_pos : 0 < crest := by unfold crest; positivity

lemma crest_le : crest ≤ 1 / 2 := by
  unfold crest
  rw [one_div]
  refine inv_anti₀ two_pos (Real.le_sqrt_of_sq_le ?_)
  nlinarith [Real.two_le_pi]

lemma gau_width {h : ℝ} (hh : 0 ≤ h) : (gau 1).real {x | |x| ≤ h} ≤ crest * (2 * h) := by
  have e : {x : ℝ | |x| ≤ h} = Icc (-h) h := by ext x; exact box_iff.symm
  have ms : MeasurableSet (Icc (-h) h) := measurableSet_Icc
  rw [e, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  have b : ∀ x, gaussianPDFReal 0 1 x ≤ crest := fun x => by
    rw [gaussianPDFReal, crest, NNReal.coe_one, mul_one]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    rw [neg_div]; exact neg_nonpos.2 (by positivity)
  refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (by simp)) ms fun x _ => b x).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  exact le_of_eq (by ring)

/-- **Interval bounds are density bounds.** -/
theorem dense_bound {κ : Measure ℝ} [IsProbabilityMeasure κ] {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m r : ℝ, 0 ≤ r → κ.real {x | |x - m| ≤ r} ≤ C * (2 * r)) :
    κ ≤ ENNReal.ofReal C • (volume : Measure ℝ) := by
  have inc : ∀ x y, x ≤ y → cdf κ y - cdf κ x ≤ C * (y - x) := fun x y hxy => by
    have a := (cdf κ).measure_Ioc x y
    rw [measure_cdf] at a
    have b : κ.real (Ioc x y) = cdf κ y - cdf κ x := by
      rw [measureReal_def, a, ENNReal.toReal_ofReal (sub_nonneg.2 (monotone_cdf κ hxy))]
    rw [← b]
    have c := h ((x + y) / 2) ((y - x) / 2) (by linarith)
    refine (measureReal_mono fun z hz => ?_).trans (c.trans (le_of_eq (by ring)))
    rw [mem_ofPred_eq, abs_le]
    constructor <;> linarith [hz.1, hz.2]
  let g : StieltjesFunction ℝ :=
    { toFun := fun x => C * x - cdf κ x
      mono' := fun x y hxy => by have := inc x y hxy; simp only; linarith
      right_continuous' := fun x =>
        (continuous_const.mul continuous_id).continuousWithinAt.sub ((cdf κ).right_continuous x) }
  have e : (g + cdf κ).measure = ENNReal.ofReal C • (volume : Measure ℝ) := by
    refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
    have s : ∀ x, (g + cdf κ) x = C * x := fun x => by
      rw [StieltjesFunction.add_apply]; show C * x - cdf κ x + cdf κ x = C * x; ring
    rw [StieltjesFunction.measure_Ioc, s, s, Measure.smul_apply, Real.volume_Ioc, smul_eq_mul,
      ← ENNReal.ofReal_mul hC, mul_sub]
  rw [← e, StieltjesFunction.measure_add, measure_cdf]
  exact Measure.le_add_left le_rfl

lemma clamp_close (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  have h0 := abs_nonneg (a - b)
  rw [abs_le]
  constructor <;> rcases max_cases 0 (min 1 a) with h | h <;>
    rcases max_cases 0 (min 1 b) with h' | h' <;> rcases min_cases 1 a with g | g <;>
    rcases min_cases 1 b with g' | g' <;> linarith

lemma tent_lip (m h : ℝ) {τ : ℝ} (hτ : 0 < τ) : Lip 1 fun x => min 1 τ * tent m h τ x := by
  intro x y
  have t0 : 0 ≤ min 1 τ := le_min zero_le_one hτ.le
  have a : |tent m h τ x - tent m h τ y| ≤ |x - y| / τ := by
    refine (clamp_close _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hτ]
    refine div_le_div_of_nonneg_right ?_ hτ.le
    rw [show h + τ - |x - m| - (h + τ - |y - m|) = |y - m| - |x - m| by ring, abs_sub_comm x y]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
    congr 1; ring
  calc |min 1 τ * tent m h τ x - min 1 τ * tent m h τ y| =
        min 1 τ * |tent m h τ x - tent m h τ y| := by rw [← mul_sub, abs_mul, abs_of_nonneg t0]
    _ ≤ τ * (|x - y| / τ) := mul_le_mul (min_le_right _ _) a (abs_nonneg _) hτ.le
    _ = 1 * |x - y| := by field_simp

/-- **Averages of bounded Lipschitz functions determine a law.** -/
theorem law_unique {κ κ' : Measure ℝ} [IsProbabilityMeasure κ] [IsProbabilityMeasure κ']
    (h : ∀ ψ : ℝ → ℝ, Lip 1 ψ → (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) → ∫ x, ψ x ∂κ = ∫ x, ψ x ∂κ') :
    κ = κ' := by
  have te : ∀ m r τ : ℝ, 0 < τ → ∫ x, tent m r τ x ∂κ = ∫ x, tent m r τ x ∂κ' := fun m r τ hτ => by
    have t0 : 0 < min 1 τ := lt_min one_pos hτ
    have a := h _ (tent_lip m r hτ) (fun x => mul_nonneg t0.le (tent_nonneg _ _ _ _)) fun x =>
      mul_le_one₀ (min_le_left _ _) (tent_nonneg _ _ _ _) (tent_le_one _ _ _ _)
    rw [integral_const_mul, integral_const_mul] at a
    exact mul_left_cancel₀ t0.ne' a
  have half : ∀ (μ μ' : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'],
      (∀ m r τ : ℝ, 0 < τ → ∫ x, tent m r τ x ∂μ = ∫ x, tent m r τ x ∂μ') →
      ∀ a b : ℝ, μ.real (Icc a b) ≤ μ'.real (Icc a b) := fun μ μ' _ _ he a b => by
    have s : ∀ t : ℝ, {x : ℝ | |x - (a + b) / 2| ≤ (b - a) / 2 + t} = Icc (a - t) (b + t) := fun t => by
      ext x
      rw [mem_ofPred_eq, abs_le, mem_Icc]
      constructor <;> rintro ⟨q1, q2⟩ <;> constructor <;> linarith
    have s0 := s 0
    simp only [add_zero, sub_zero] at s0
    have b1 : ∀ n : ℕ, μ.real (Icc a b) ≤ μ'.real (Icc (a - 1 / (n + 1)) (b + 1 / (n + 1))) := fun n => by
      have t0 : (0 : ℝ) < 1 / (n + 1) := by positivity
      rw [← s0, ← s]
      refine (ball_le_tent μ t0).trans ?_
      rw [he _ _ _ t0]
      exact tent_le_ball μ' t0
    have anti : Antitone fun n : ℕ => Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)) :=
      fun n k hnk => by
        have : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
        exact Icc_subset_Icc (by linarith) (by linarith)
    have lim := tendsto_measure_iInter_atTop (μ := μ')
      (s := fun n : ℕ => Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)))
      (fun n => measurableSet_Icc.nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
    have inter : ⋂ n : ℕ, Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)) = Icc a b := by
      ext x
      simp only [mem_iInter, mem_Icc]
      have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      constructor
      · intro hx
        constructor
        · have := ge_of_tendsto' (tendsto_const_nhds.add z) fun n => (by linarith [(hx n).1] : a ≤ x + 1 / ((n : ℝ) + 1))
          linarith
        · have := ge_of_tendsto' (tendsto_const_nhds.add z) fun n => (hx n).2
          linarith
      · intro hx n
        have t0 : (0 : ℝ) < 1 / (n + 1) := by positivity
        constructor <;> linarith [hx.1, hx.2]
    rw [inter] at lim
    exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) b1
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  have := le_antisymm (half κ κ' te a b) (half κ' κ (fun m r τ hτ => (te m r τ hτ).symm) a b)
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 this

section jump
variable {ψ : ℝ → ℝ}

/-- Continuous version of `push`. -/
def slide (c τ x : ℝ) : ℝ := x + c * max (-1) (min 1 (x / τ))

lemma slide_eq {c τ x : ℝ} (hτ : 0 < τ) (hx : τ < |x|) : slide c τ x = push c x := by
  unfold slide push sgn
  rcases lt_abs.1 hx with h | h
  · have : 1 ≤ x / τ := by rw [le_div_iff₀ hτ]; linarith
    rw [min_eq_left this, max_eq_right (by norm_num), if_pos (by linarith)]
  · have : x / τ ≤ -1 := by rw [div_le_iff₀ hτ]; linarith
    rw [max_eq_left ((min_le_right _ _).trans this), if_neg (by linarith)]

lemma push_int (κ : Measure ℝ) [IsProbabilityMeasure κ] (hψ : Lip 1 ψ) (h0 : ∀ x, 0 ≤ ψ x)
    (h1 : ∀ x, ψ x ≤ 1) (c : ℝ) : Integrable (fun x => ψ (push c x)) κ :=
  Integrable.of_bound (hψ.short.cont.measurable.comp (push_meas c)).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact h1 _)

lemma slide_close (κ : Measure ℝ) [IsProbabilityMeasure κ] (hψ : Lip 1 ψ) (h0 : ∀ x, 0 ≤ ψ x)
    (h1 : ∀ x, ψ x ≤ 1) (c : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    |∫ x, ψ (push c x) ∂κ - ∫ x, ψ (slide c τ x) ∂κ| ≤ κ.real {x | |x - 0| ≤ τ} := by
  have hs : Continuous (slide c τ) := by unfold slide; fun_prop
  have i2 : Integrable (fun x => ψ (slide c τ x)) κ :=
    Integrable.of_bound (hψ.short.cont.comp hs).measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact h1 _)
  rw [← integral_sub (push_int κ hψ h0 h1 c) i2]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_indicator_one (ball_set 0 τ)]
  refine integral_mono ((push_int κ hψ h0 h1 c).sub i2).abs
    ((integrable_const (1 : ℝ)).indicator (ball_set 0 τ)) fun x => ?_
  by_cases hx : x ∈ {x : ℝ | |x - 0| ≤ τ}
  · rw [indicator_of_mem hx]
    simp only [Pi.one_apply]
    rw [abs_le]; constructor <;> linarith [h0 (push c x), h1 (push c x), h0 (slide c τ x), h1 (slide c τ x)]
  · rw [indicator_of_notMem hx]
    have : τ < |x| := by rw [mem_ofPred_eq, not_le, sub_zero] at hx; exact hx
    simp only [slide_eq hτ this, sub_self, abs_zero, le_refl]

/-- Averages after the push converge although the push jumps at zero. -/
theorem push_lim {ι : Type*} {U : Filter ι} [U.NeBot] {κs : ι → ProbabilityMeasure ℝ}
    {κ : ProbabilityMeasure ℝ} (h : Tendsto κs U (𝓝 κ))
    (hs : ∀ i, ∀ τ : ℝ, 0 ≤ τ → (κs i : Measure ℝ).real {x | |x - 0| ≤ τ} ≤ crest * (2 * τ))
    (hk : ∀ τ : ℝ, 0 ≤ τ → (κ : Measure ℝ).real {x | |x - 0| ≤ τ} ≤ crest * (2 * τ))
    (hψ : Lip 1 ψ) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, ψ x ≤ 1) (c : ℝ) :
    Tendsto (fun i => ∫ x, ψ (push c x) ∂(κs i : Measure ℝ)) U
      (𝓝 (∫ x, ψ (push c x) ∂(κ : Measure ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hτ : 0 < ε / 4 := by positivity
  have hsl : Continuous (slide c (ε / 4)) := by unfold slide; fun_prop
  have a := lim_int h (hψ.short.cont.comp hsl) (C := 1) fun x => by
    rw [Function.comp_apply, abs_of_nonneg (h0 _)]; exact h1 _
  have sm : crest * (2 * (ε / 4)) ≤ ε / 4 := by nlinarith [crest_le]
  filter_upwards [Metric.tendsto_nhds.1 a (ε / 4) hτ] with i hi
  have b1 := (slide_close (κs i : Measure ℝ) hψ h0 h1 c hτ).trans ((hs i _ hτ.le).trans sm)
  have b2 := (slide_close (κ : Measure ℝ) hψ h0 h1 c hτ).trans ((hk _ hτ.le).trans sm)
  simp only [Real.dist_eq, Function.comp_apply] at hi ⊢
  rw [abs_lt] at hi ⊢
  rw [abs_le] at b1 b2
  constructor <;> linarith [hi.1, hi.2, b1.1, b1.2, b2.1, b2.2]

end jump

lemma Gathers.mono {ε : ℝ} {ψ : ℝ → ℝ} {a a' η η' : ℝ} (h : Gathers u ε ψ a η) (ha : |a - a'| + η ≤ η') :
    Gathers u ε ψ a' η' := fun n d hg => by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h n d hg)
    (fun _ => bot_le) fun k => measure_mono ?_
  rintro X ⟨q, o, hq, hm⟩
  refine ⟨q, o, hq, ?_⟩
  have := abs_sub_le (meanOf ψ (X * q)) a a'
  linarith

lemma Gathers.flip {ε : ℝ} {ψ : ℝ → ℝ} {a η : ℝ} (h : Gathers u ε ψ a η) :
    Gathers u ε (fun x => ψ (-x)) a η := fun n d hg => by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h n d hg)
    (fun _ => bot_le) fun k => measure_mono ?_
  rintro X ⟨q, o, hq, hm⟩
  refine ⟨-q, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, o]
  · rw [Matrix.mul_neg]; unfold absScore at hq ⊢; simpa only [Matrix.neg_apply, abs_neg] using hq
  · rw [Matrix.mul_neg]; unfold meanOf at hm ⊢; simpa only [Matrix.neg_apply] using hm

lemma mesh_total {N : ℕ} (hN : 0 < N) : ∑ i ∈ Finset.range N, mesh N i = 1 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← NNReal.coe_inj, NNReal.coe_sum]
  simp only [mesh_coe, Finset.sum_const, Finset.card_range, nsmul_eq_mul, NNReal.coe_one]
  field_simp

/-- Undo the push. -/
lemma pull_push {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : push (-c) (push c x) = x := by
  unfold push sgn
  split_ifs with h1 h2 h2 <;> linarith

/-- The law before the push. -/
structure Core (u : ℝ) (R : ℝ → ℝ) (κ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure κ
  dens : κ ≤ ENNReal.ofReal crest • (volume : Measure ℝ)
  charge : ∀ m r : ℝ, 0 < r → 0 < κ.real {x | |x - m| ≤ r}
  sq : Integrable (fun x => x ^ 2) κ
  even : κ.map (fun x => -x) = κ
  gathers : ∀ η > 0, ∃ ε > 0, ∀ ψ : ℝ → ℝ, Lip 1 ψ → (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
    Gathers u ε ψ (∫ x, ψ (push (R 1) x) ∂κ) η
  paths : ∃ (K M : ℕ → ℕ) (p : ℕ → ℕ → ℝ → ℝ) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
    (∀ j, j ≤ K j ∧ 2 ≤ K j ∧ 0 < M j ∧ (∀ k, Monotone (p j k)) ∧ (∀ k x, |p j k x| ≤ 1) ∧
      Guided R (K j) (M j) (1 / (j + 1)) (p j)) ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ C, (∀ x, |f x| ≤ C) → Tendsto (fun j => ∫ x, f x
      ∂(trail (fun i => slope R (K j) (i / M j)) (mesh (K j * M j)) (p j) (K j * M j))) U
      (𝓝 (∫ x, f x ∂κ))

/-- **The limit law exists.** Averages over every near optimal direction converge to averages of one
symmetric law, which has a bounded density and charges every interval. -/
theorem core_exists (hP : PressureFormula) (h : Best u R) (hu : 0 < u) : ∃ κ, Core u R κ := by
  have c0 : 0 ≤ R 1 := (best_last h hu).le
  choose ε ε0 K hK hK2 M hM p hp hpb gd G using
    fun j : ℕ => gather hP h hu (show (0 : ℝ) < 1 / (j + 1) by positivity) j
  have K0 : ∀ j, 0 < K j := fun j => by have := hK2 j; omega
  have N0 : ∀ j, 0 < K j * M j := fun j => Nat.mul_pos (K0 j) (hM j)
  have mp : ∀ j k, Measurable (p j k) := fun j k => (hp j k).measurable
  let l : ℕ → ℕ → ℝ := fun j i => slope R (K j) (i / M j)
  have hl : ∀ j i, 0 ≤ l j i := fun j i => slope_nonneg h.1.toCone _ _
  let κs : ℕ → ProbabilityMeasure ℝ := fun j =>
    ⟨trail (l j) (mesh (K j * M j)) (p j) (K j * M j), trail_prob (mp j) _⟩
  have sq : ∀ j, Integrable (fun x => x ^ 2) (κs j : Measure ℝ) ∧
      ∫ x, x ^ 2 ∂(κs j : Measure ℝ) ≤ 2 * (R 0 - R 1) ^ 2 + 2 := fun j => by
    refine trail_sq (hl j) (mp j) (hpb j) ?_ ?_
    · have := late_drift h.1.toCone (K0 j) (hM j) (J := 0) (Nat.zero_le _) (t := 0)
        (left_mem_Icc.2 zero_le_one) (node_mem _ _).1
      simpa only [Nat.sub_zero, zero_add] using this
    · rw [← NNReal.coe_sum, mesh_total (N0 j)]; simp
  have wide : ∀ j, ∀ m r : ℝ, 0 ≤ r → (κs j : Measure ℝ).real {x | |x - m| ≤ r} ≤ crest * (2 * r) :=
    fun j m r hr => by
      have a := trail_spread (l := l j) (d := mesh (K j * M j)) (p := p j) (N := K j * M j) (hl j)
        (mesh_ne (N0 j)) (hp j) m r
      rw [mesh_total (N0 j)] at a
      exact a.trans (gau_width hr)
  obtain ⟨κ, U, hU, lim⟩ := weak_limit sq
  have wideκ : ∀ m r : ℝ, 0 ≤ r → (κ : Measure ℝ).real {x | |x - m| ≤ r} ≤ crest * (2 * r) :=
    fun m r hr => ball_upper lim (G := fun r => crest * (2 * r)) (by fun_prop)
      (Eventually.of_forall fun j => wide j) m hr
  -- averages at one stage are close to the limit
  have near : ∀ i, ∀ ψ : ℝ → ℝ, Lip 1 ψ → (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
      |∫ x, ψ (push (R 1) x) ∂(κs i : Measure ℝ) - ∫ x, ψ (push (R 1) x) ∂(κ : Measure ℝ)| ≤
        1 / (i + 1) := fun i ψ hψ h0 h1 => by
    have a := push_lim lim (fun j => wide j 0) (wideκ 0) hψ h0 h1 (R 1)
    have b := (tendsto_const_nhds (x := ∫ x, ψ (push (R 1) x) ∂(κs i : Measure ℝ))).sub a |>.abs
    have z := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU).const_add
      (1 / ((i : ℝ) + 1))
    rw [add_zero] at z
    exact le_of_tendsto_of_tendsto' b z fun j =>
      meet hP hu (ε0 i) (ε0 j) (G i ψ hψ h0 h1) (G j ψ hψ h0 h1)
  have gath : ∀ η > 0, ∃ ε > 0, ∀ ψ : ℝ → ℝ, Lip 1 ψ → (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
      Gathers u ε ψ (∫ x, ψ (push (R 1) x) ∂(κ : Measure ℝ)) η := fun η hη => by
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (half_pos hη)
    refine ⟨ε i, ε0 i, fun ψ hψ h0 h1 => (G i ψ hψ h0 h1).mono ?_⟩
    refine (add_le_add (near i ψ hψ h0 h1) le_rfl).trans ?_
    linarith
  refine ⟨κ, inferInstance, dense_bound crest_pos.le wideκ, fun m r hr => ?_,
    (sq_upper lim (Eventually.of_forall sq)).1, ?_, gath, K, M, p, U, hU,
    fun j => ⟨hK j, hK2 j, hM j, hp j, hpb j, gd j⟩, fun f hf C hC => lim_int lim hf hC⟩
  · obtain ⟨a, a0, k₀, ha⟩ := trail_floor h.1.toCone m (half_pos hr)
    have := ball_lower lim (m := m) (r := r / 2) (a := a) (half_pos hr) (by
      filter_upwards [hU (eventually_ge_atTop k₀)] with j hj
      exact ha (K j) ((show k₀ ≤ j from hj).trans (hK j)) (K0 j) (M j) (hM j) (p j) (mp j) (hpb j))
    rw [add_halves] at this
    exact a0.trans_le this
  · have pp : Measurable (push (R 1)) := push_meas _
    have mn : Measurable fun x : ℝ => -x := measurable_neg
    have pr : IsProbabilityMeasure ((κ : Measure ℝ).map fun x => -x) :=
      Measure.isProbabilityMeasure_map mn.aemeasurable
    have p1 : IsProbabilityMeasure ((κ : Measure ℝ).map (push (R 1))) :=
      Measure.isProbabilityMeasure_map pp.aemeasurable
    have p2 : IsProbabilityMeasure (((κ : Measure ℝ).map fun x => -x).map (push (R 1))) :=
      Measure.isProbabilityMeasure_map pp.aemeasurable
    have null : ∀ᵐ x ∂(κ : Measure ℝ), x ≠ 0 := by
      have a := wideκ 0 0 le_rfl
      have b : (κ : Measure ℝ).real {x | |x - 0| ≤ 0} = 0 :=
        le_antisymm (by simpa using a) measureReal_nonneg
      rw [measureReal_eq_zero_iff] at b
      refine measure_mono_null (fun x hx => ?_) b
      have : x = 0 := not_not.1 hx
      simp [this]
    have key : ((κ : Measure ℝ).map fun x => -x).map (push (R 1)) = (κ : Measure ℝ).map (push (R 1)) := by
      refine law_unique fun ψ hψ h0 h1 => ?_
      have cψ := hψ.short.cont
      have e0 : ∫ y, ψ (push (R 1) y) ∂((κ : Measure ℝ).map fun x => -x) =
          ∫ x, ψ (push (R 1) (-x)) ∂(κ : Measure ℝ) :=
        integral_map mn.aemeasurable (cψ.measurable.comp pp).aestronglyMeasurable
      rw [integral_map pp.aemeasurable cψ.aestronglyMeasurable,
        integral_map pp.aemeasurable cψ.aestronglyMeasurable, e0]
      have hψ' : Lip 1 fun x => ψ (-x) := fun x y => by
        refine (hψ (-x) (-y)).trans (le_of_eq ?_)
        rw [show -x - -y = -(x - y) by ring, abs_neg]
      have e : ∫ x, ψ (push (R 1) (-x)) ∂(κ : Measure ℝ) =
          ∫ x, (fun y => ψ (-y)) (push (R 1) x) ∂(κ : Measure ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [null] with x hx
        congr 1
        unfold push sgn
        rcases lt_or_gt_of_ne hx with q | q
        · rw [if_pos (by linarith), if_neg (by linarith)]; ring
        · rw [if_neg (by linarith), if_pos q.le]; ring
      rw [e]
      have all : ∀ η > 0, |∫ x, (fun y => ψ (-y)) (push (R 1) x) ∂(κ : Measure ℝ) -
          ∫ x, ψ (push (R 1) x) ∂(κ : Measure ℝ)| ≤ η := fun η hη => by
        obtain ⟨e1, e10, g1⟩ := gath (η / 2) (half_pos hη)
        have := meet hP hu e10 e10 (g1 _ hψ' (fun x => h0 _) fun x => h1 _) (g1 ψ hψ h0 h1).flip
        rwa [add_halves] at this
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => by
        rw [zero_add]; exact all η hη) (abs_nonneg _)))
    have un : ∀ μ : Measure ℝ, (μ.map (push (R 1))).map (push (-R 1)) = μ := fun μ => by
      rw [Measure.map_map (push_meas _) pp]
      have : push (-R 1) ∘ push (R 1) = id := funext fun x => pull_push c0 x
      rw [this, Measure.map_id]
    rw [← un ((κ : Measure ℝ).map fun x => -x), key, un]

end GaussianRounds

#print axioms GaussianRounds.dense_bound
#print axioms GaussianRounds.law_unique
#print axioms GaussianRounds.push_lim
#print axioms GaussianRounds.core_exists
