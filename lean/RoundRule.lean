import RoundCost
import RoundUneven
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The optimum for unequal groups. A split gives each observation a sign, possibly at random, and its
score is the covariance of sign and observation divided by the standard deviation of the sign. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

/-- Covariance of a sign, or of its conditional mean, with an observation, divided by the standard
deviation of the sign. -/
def covar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S Y : Ω → ℝ) : ℝ :=
  (∫ ω, S ω * Y ω ∂μ - (∫ ω, S ω ∂μ) * ∫ ω, Y ω ∂μ) / √(1 - (∫ ω, S ω ∂μ) ^ 2)

/-- Conditional means of a sign that is not almost surely constant. -/
structure Rule {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Ω → ℝ) : Prop where
  meas : Measurable S
  le : ∀ ω, |S ω| ≤ 1
  mean : |∫ ω, S ω ∂μ| < 1

/-- The best score of a split of a law in the region of `m` rounds. A split of `ν` is given by the
conditional mean `s (x 0)` of the sign at the observation `x 0`, so the sign takes the value one with
probability `(1 + s (x 0)) / 2`. -/
def splitBest (u : ℝ) (m : ℕ) : ℝ := sSup {v | ∃ ν ∈ Access.roundRegion 1 m u, ∃ s : ℝ → ℝ,
  Measurable s ∧ Rule ν (fun x => s (x 0)) ∧ v = covar ν (fun x => s (x 0)) fun x => x 0}

section covar
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S X Y : Ω → ℝ}

lemma Rule.int (h : Rule μ S) : Integrable S μ :=
  Integrable.of_bound h.meas.aestronglyMeasurable 1 (Eventually.of_forall h.le)

omit [IsProbabilityMeasure μ] in
lemma Rule.mul (h : Rule μ S) (hY : Integrable Y μ) : Integrable (fun ω => S ω * Y ω) μ :=
  hY.bdd_mul h.meas.aestronglyMeasurable (Eventually.of_forall h.le)

omit [IsProbabilityMeasure μ] in
lemma Rule.gap (h : Rule μ S) : 0 < 1 - (∫ ω, S ω ∂μ) ^ 2 := by
  have := (sq_lt_one_iff_abs_lt_one _).2 h.mean
  linarith

/-- The score of a split moves by at most the root mean square error. -/
lemma covar_close (h : Rule μ S) (hY : MemLp Y 2 μ) (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 < ε)
    (hd : ∫ ω, (Y ω - X ω) ^ 2 ∂μ ≤ ε ^ 2) : covar μ S Y ≤ covar μ S X + ε := by
  set z := ∫ ω, S ω ∂μ with hz
  set a := √(1 - z ^ 2) with ha
  have a0 : 0 < a := Real.sqrt_pos.2 h.gap
  have as : a ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h.gap.le
  have iY := hY.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have iX := hX.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have iD : Integrable (fun ω => (Y ω - X ω) ^ 2) μ := (hY.sub hX).integrable_sq
  have lS : MemLp S 2 μ := MemLp.of_bound h.meas.aestronglyMeasurable 1 (Eventually.of_forall h.le)
  have sS : ∫ ω, S ω ^ 2 ∂μ ≤ 1 := by
    have : ∫ ω, S ω ^ 2 ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono lS.integrable_sq (integrable_const _)
      fun ω => (sq_le_one_iff_abs_le_one _).2 (h.le ω)
    simpa using this
  have iT : Integrable (fun ω => (S ω - z) ^ 2) μ := (lS.sub (memLp_const z)).integrable_sq
  have eT : ∫ ω, (S ω - z) ^ 2 ∂μ ≤ a ^ 2 := by
    have e : ∀ ω, (S ω - z) ^ 2 = S ω ^ 2 - 2 * z * S ω + z ^ 2 := fun ω => by ring
    simp only [e]
    have i3 : Integrable (fun ω => S ω ^ 2 - 2 * z * S ω) μ := lS.integrable_sq.sub (h.int.const_mul _)
    rw [integral_add i3 (integrable_const _), integral_sub lS.integrable_sq (h.int.const_mul _), integral_const_mul, ← hz, as]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linarith
  have key : covar μ S Y - covar μ S X = ∫ ω, (S ω - z) * (Y ω - X ω) / a ∂μ := by
    have e : ∀ ω, (S ω - z) * (Y ω - X ω) = (S ω * Y ω - S ω * X ω) - (z * Y ω - z * X ω) :=
      fun ω => by ring
    rw [integral_div]
    simp only [e]
    have i3 : Integrable (fun ω => S ω * Y ω - S ω * X ω) μ := (h.mul iY).sub (h.mul iX)
    have i4 : Integrable (fun ω => z * Y ω - z * X ω) μ := (iY.const_mul z).sub (iX.const_mul z)
    rw [integral_sub i3 i4,
      integral_sub (h.mul iY) (h.mul iX), integral_sub (iY.const_mul z) (iX.const_mul z),
      integral_const_mul, integral_const_mul, covar, covar, ← hz, ← ha]
    ring
  have i1 : Integrable (fun ω => (S ω - z) * (Y ω - X ω) / a) μ :=
    ((lS.sub (memLp_const z)).integrable_mul (hY.sub hX)).div_const a
  have up : ∫ ω, (S ω - z) * (Y ω - X ω) / a ∂μ ≤
      ∫ ω, (ε / (2 * a ^ 2) * (S ω - z) ^ 2 + 1 / (2 * ε) * (Y ω - X ω) ^ 2) ∂μ := by
    refine integral_mono i1 ((iT.const_mul _).add (iD.const_mul _)) fun ω => ?_
    have e : ε / (2 * a ^ 2) * (S ω - z) ^ 2 + 1 / (2 * ε) * (Y ω - X ω) ^ 2 -
        (S ω - z) * (Y ω - X ω) / a = 1 / (2 * ε) * (ε * (S ω - z) / a - (Y ω - X ω)) ^ 2 := by
      field_simp; ring
    have : 0 ≤ 1 / (2 * ε) * (ε * (S ω - z) / a - (Y ω - X ω)) ^ 2 := by positivity
    simp only
    linarith
  rw [integral_add (iT.const_mul _) (iD.const_mul _), integral_const_mul, integral_const_mul] at up
  have b1 := mul_le_mul_of_nonneg_left eT (by positivity : 0 ≤ ε / (2 * a ^ 2))
  have b2 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 / (2 * ε))
  have e1 : ε / (2 * a ^ 2) * a ^ 2 = ε / 2 := by field_simp
  have e2 : 1 / (2 * ε) * ε ^ 2 = ε / 2 := by field_simp
  linarith

/-- A split that depends on more information can be read off the observation alone. -/
lemma rule_of (hm : Measurable S) (hb : ∀ ω, |S ω| ≤ 1) (mY : Measurable Y) (hY : Integrable Y μ) :
    ∃ s : ℝ → ℝ, Measurable s ∧ (∀ y, |s y| ≤ 1) ∧ ∫ ω, s (Y ω) ∂μ = ∫ ω, S ω ∂μ ∧
      ∫ ω, s (Y ω) * Y ω ∂μ = ∫ ω, S ω * Y ω ∂μ := by
  have le := mY.comap_le
  have iS : Integrable S μ := Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have mf : Measurable[MeasurableSpace.comap Y inferInstance] (μ[S | MeasurableSpace.comap Y inferInstance]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨g, mg, eg⟩ := mf.exists_eq_measurable_comp
  have bd := ae_bdd_abs_condExp_of_ae_bdd_abs (m := MeasurableSpace.comap Y inferInstance) (R := (1 : ℝ))
    (f := S) (μ := μ) (Eventually.of_forall hb)
  have ae : (fun ω => max (-1) (min 1 (g (Y ω)))) =ᵐ[μ] μ[S | MeasurableSpace.comap Y inferInstance] := by
    filter_upwards [bd] with ω h
    rw [eg] at h ⊢
    simp only [Function.comp] at h ⊢
    have h2 := abs_le.1 h
    rw [min_eq_right h2.2, max_eq_right h2.1]
  refine ⟨fun y => max (-1) (min 1 (g y)), by fun_prop, fun y => abs_le.2 ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩, ?_, ?_⟩
  · rw [integral_congr_ae ae]; exact integral_condExp le
  · have iP : Integrable (Y * S) μ := by
      have := hY.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hb)
      exact this.congr (Eventually.of_forall fun ω => mul_comm _ _)
    have a := condExp_mul_of_stronglyMeasurable_left (m := MeasurableSpace.comap Y inferInstance)
      (μ := μ) (comap_measurable Y).stronglyMeasurable iP iS
    have b := integral_condExp (μ := μ) (f := Y * S) le
    have c : ∫ ω, S ω * Y ω ∂μ = ∫ ω, (Y * S) ω ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    rw [c, ← b]
    refine integral_congr_ae ?_
    filter_upwards [a, ae] with ω h1 h2
    rw [h1, h2, Pi.mul_apply, mul_comm]

/-- The score of a split as an average of the skew function, for every displacement. -/
lemma covar_skew (h : Rule μ S) : ∃ θ, ∀ (Y : Ω → ℝ), Integrable Y μ → ∀ ξ,
    covar μ S Y ≤ ∫ ω, skew θ (Y ω + ξ) ∂μ := by
  set z := ∫ ω, S ω ∂μ with hz
  set a := √(1 - z ^ 2) with ha
  have a0 : 0 < a := Real.sqrt_pos.2 h.gap
  have as : a ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h.gap.le
  set θ := Real.arsinh (z / a)
  have hs : Real.sinh θ = z / a := Real.sinh_arsinh _
  have hch : Real.cosh θ = 1 / a := by
    refine (sq_eq_sq₀ (Real.cosh_pos θ).le (by positivity : 0 ≤ 1 / a)).1 ?_
    rw [Real.cosh_sq, hs]
    field_simp
    rw [as]; ring
  refine ⟨θ, fun Y hY ξ => ?_⟩
  have i1 : Integrable (fun ω => (Real.cosh θ * S ω - Real.sinh θ) * (Y ω + ξ)) μ := by
    have e : ∀ ω, (Real.cosh θ * S ω - Real.sinh θ) * (Y ω + ξ) = Real.cosh θ * (S ω * Y ω) +
        Real.cosh θ * ξ * S ω - Real.sinh θ * (Y ω + ξ) := fun ω => by ring
    simp only [e]
    exact (((h.mul hY).const_mul _).add (h.int.const_mul _)).sub ((hY.add (integrable_const ξ)).const_mul _)
  have i2 : Integrable (fun ω => skew θ (Y ω + ξ)) μ := by
    have := hY.add (integrable_const ξ)
    exact (this.abs.const_mul _).sub (this.const_mul _)
  refine le_trans (le_of_eq ?_) (integral_mono i1 i2 fun ω => skew_ge_sign θ _ (h.le ω))
  have e : ∀ ω, (Real.cosh θ * S ω - Real.sinh θ) * (Y ω + ξ) = 1 / a * (S ω * Y ω) - z / a * Y ω +
      (ξ / a * S ω - z / a * ξ) := fun ω => by rw [hs, hch]; ring
  simp only [e]
  have i3 : Integrable (fun ω => 1 / a * (S ω * Y ω) - z / a * Y ω) μ :=
    ((h.mul hY).const_mul _).sub (hY.const_mul _)
  have i4 : Integrable (fun ω => ξ / a * S ω - z / a * ξ) μ :=
    (h.int.const_mul _).sub (integrable_const _)
  rw [integral_add i3 i4, integral_sub ((h.mul hY).const_mul _) (hY.const_mul _), integral_sub (h.int.const_mul _)
      (integrable_const _), integral_const_mul, integral_const_mul, integral_const_mul, ← hz, covar,
    ← hz, ← ha]
  simp only [integral_const, probReal_univ, smul_eq_mul]
  ring

end covar

/-- Laws at small distance have a coupling with small mean square error. -/
lemma near_pair {μ ν : Measure (Fin 1 → ℝ)} (hν : MemLp (fun x : Fin 1 → ℝ => x 0) 2 ν)
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) (h : Access.W2 μ ν < ENNReal.ofReal ε) :
    ∃ γ : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)), IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧
      γ.map Prod.snd = ν ∧ MemLp (fun p => p.1 0) 2 γ ∧ MemLp (fun p => p.2 0) 2 γ ∧
      ∫ p, (p.1 0 - p.2 0) ^ 2 ∂γ ≤ ε ^ 2 := by
  obtain ⟨γ, h1, h2, h3⟩ := Access.exists_cost h
  have pγ : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have a := congrArg (fun κ : Measure (Fin 1 → ℝ) => κ univ) h2
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using a
  set f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun p => p.1 0 - p.2 0
  have mf : Measurable f := by fun_prop
  have n2 : eLpNorm f 2 γ < ENNReal.ofReal ε := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    refine lt_of_le_of_lt (le_of_eq ?_) h3
    rw [Access.cost, ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun p => ?_
    rw [Access.elen_sq]
    simp only [f, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.sub_apply]
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 1
    rw [Real.rpow_two, sq_abs, pow_two]
  have lf : MemLp f 2 γ := ⟨mf.aestronglyMeasurable, n2.trans ENNReal.ofReal_lt_top⟩
  have l2 : MemLp (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.2 0) 2 γ := by
    rw [← h2] at hν
    exact (memLp_map_measure_iff (measurable_pi_apply 0).aestronglyMeasurable
      measurable_snd.aemeasurable).1 hν
  have l1 : MemLp (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 0) 2 γ := by
    have e : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 0) = f + fun p => p.2 0 := by
      funext p; simp [f]
    rw [e]; exact lf.add l2
  refine ⟨γ, pγ, h1, h2, l1, l2, ?_⟩
  have a := lf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [ENNReal.toReal_ofNat] at a
  have I0 : 0 ≤ ∫ p, f p ^ 2 ∂γ := integral_nonneg fun _ => sq_nonneg _
  have e : ∫ p, ‖f p‖ ^ (2 : ℝ) ∂γ = ∫ p, f p ^ 2 ∂γ :=
    integral_congr_ae (Eventually.of_forall fun p => by simp)
  rw [e] at a
  rw [a, ENNReal.ofReal_lt_ofReal_iff hε] at n2
  have b := Real.rpow_lt_rpow (Real.rpow_nonneg I0 _) n2 (z := 2) (by norm_num)
  rw [← Real.rpow_mul I0, inv_mul_cancel₀ (by norm_num), Real.rpow_one, Real.rpow_two] at b
  exact b.le

/-- **Transfer of splits.** A split of observations whose law is close to `ν` gives a split of `ν` with
the same mean and almost the same score. -/
theorem covar_near {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} {Y : Ω → Fin 1 → ℝ} (hS : Rule P S) (mY : Measurable Y) {ν : Measure (Fin 1 → ℝ)}
    (hν : MemLp (fun x : Fin 1 → ℝ => x 0) 2 ν) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    (h : Access.W2 (P.map Y) ν < ENNReal.ofReal ε) :
    ∃ s : ℝ → ℝ, Measurable s ∧ Rule ν (fun x => s (x 0)) ∧
      covar P S (fun ω => Y ω 0) ≤ covar ν (fun x => s (x 0)) (fun x => x 0) + ε := by
  obtain ⟨γ, pγ, h1, h2, l1, l2, hd⟩ := near_pair hν hε h
  have m0 : Measurable fun x : Fin 1 → ℝ => x 0 := measurable_pi_apply 0
  have lY : MemLp (fun ω => Y ω 0) 2 P := by
    have a : MemLp (fun x : Fin 1 → ℝ => x 0) 2 (P.map Y) := by
      rw [← h1]
      exact (memLp_map_measure_iff m0.aestronglyMeasurable measurable_fst.aemeasurable).2 l1
    exact (memLp_map_measure_iff m0.aestronglyMeasurable mY.aemeasurable).1 a
  obtain ⟨s, ms, bs, s1, s2⟩ := rule_of hS.meas hS.le (m0.comp mY) (lY.integrable (by norm_num))
  simp only [Function.comp] at s1 s2
  have push : ∀ f : (Fin 1 → ℝ) → ℝ, Measurable f → ∫ p, f p.1 ∂γ = ∫ ω, f (Y ω) ∂P := fun f hf => by
    rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable, h1,
      integral_map mY.aemeasurable hf.aestronglyMeasurable]
  have pull' : ∀ f : (Fin 1 → ℝ) → ℝ, Measurable f → ∫ x, f x ∂ν = ∫ p, f p.2 ∂γ := fun f hf => by
    rw [← h2, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  have t1 := push (fun x => s (x 0)) (by fun_prop)
  have t2 := push (fun x => s (x 0) * x 0) (by fun_prop)
  have t3 := push (fun x => x 0) m0
  have rT : Rule γ fun p => s (p.1 0) := ⟨by fun_prop, fun p => bs _, by rw [t1, s1]; exact hS.mean⟩
  have c1 : covar P S (fun ω => Y ω 0) = covar γ (fun p => s (p.1 0)) fun p => p.1 0 := by
    unfold covar; rw [t1, t2, t3, s1, s2]
  have c2 := covar_close rT l1 l2 hε hd
  obtain ⟨s', ms', bs', r1, r2⟩ := rule_of rT.meas rT.le (m0.comp measurable_snd)
    (l2.integrable (by norm_num))
  simp only [Function.comp] at r1 r2
  have q1 := pull' (fun x => s' (x 0)) (by fun_prop)
  have q2 := pull' (fun x => s' (x 0) * x 0) (by fun_prop)
  have q3 := pull' (fun x => x 0) m0
  refine ⟨s', ms', ⟨by fun_prop, fun x => bs' _, by rw [q1, r1]; exact rT.mean⟩, ?_⟩
  rw [c1]
  refine c2.trans (le_of_eq ?_)
  congr 1
  unfold covar
  rw [q1, q2, q3, r1, r2]

variable {u : ℝ} {m : ℕ}

/-- Second moments of the outputs of `m` rounds are bounded. -/
lemma output_square {ν : Measure (Fin 1 → ℝ)} (h : ν ∈ Access.roundOutputs 1 m u) :
    ∫ x, x 0 ^ 2 ∂ν ≤ 2 * (m + 1) + 2 * u ^ 2 := by
  obtain ⟨S, D, hS, hD, rfl⟩ := h
  have mo : Measurable fun x : Access.Input 1 (m + 1) => ∑ j, x.2 j + u • D x := by
    have := hD.meas; fun_prop
  have key : ∀ j : Fin (m + 1), Integrable (fun x : Access.Input 1 (m + 1) => x.2 j 0 ^ 2)
      (Access.inputs (m + 1) S) ∧ ∫ x, x.2 j 0 ^ 2 ∂(Access.inputs (m + 1) S) =
        (S (j + 1) 0 0) - (S j 0 0) := by
    intro j
    have mp : MeasurePreserving (fun x : Access.Input 1 (m + 1) => x.2 j)
        (Access.inputs (m + 1) S) (Access.gauss (S (j + 1) - S j)) :=
      (measurePreserving_eval (fun j : Fin (m + 1) => Access.gauss (S (j + 1) - S j)) j).comp
        measurePreserving_snd
    have g := gauss_lift (hS.mono j j.2)
    have c0 : 0 ≤ (S (j + 1) - S j) 0 0 := (hS.mono j j.2).diag_nonneg
    have ma : AEStronglyMeasurable (fun x : Fin 1 → ℝ => x 0 ^ 2) (Access.gauss (S (j + 1) - S j)) :=
      ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable
    set c := ((S (j + 1) - S j) 0 0).toNNReal with hc
    have l : MemLp (fun x : ℝ => x) 2 (gau c) := memLp_id_gaussianReal 2
    have i2 : Integrable (fun x : Fin 1 → ℝ => x 0 ^ 2) (Access.gauss (S (j + 1) - S j)) := by
      rw [← g.map_eq, integrable_map_measure (by rw [g.map_eq]; exact ma) g.measurable.aemeasurable]
      exact l.integrable_sq
    have v1 : ∫ x, x 0 ^ 2 ∂(Access.gauss (S (j + 1) - S j)) = ∫ x, x ^ 2 ∂(gau c) := by
      rw [← g.map_eq, integral_map g.measurable.aemeasurable (by rw [g.map_eq]; exact ma)]
    have v3 : ∫ x, x ^ 2 ∂(gau c) = (S (j + 1) - S j) 0 0 := by
      have a := variance_fun_id_gaussianReal (μ := 0) (v := c)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at a
      simp only [sub_zero] at a
      rw [hc, Real.coe_toNNReal _ c0] at a
      exact a
    refine ⟨mp.integrable_comp_of_integrable i2, ?_⟩
    have v2 : ∫ x, x.2 j 0 ^ 2 ∂(Access.inputs (m + 1) S) =
        ∫ x, x 0 ^ 2 ∂(Access.gauss (S (j + 1) - S j)) := by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact ma)]
    rw [v2, v1, v3, Matrix.sub_apply]
  have l2 : MemLp (fun x => D x 0) 2 (Access.inputs (m + 1) S) := (memLp_pi_iff.1 hD.sq) 0
  have bD : ∫ x, D x 0 ^ 2 ∂(Access.inputs (m + 1) S) ≤ 1 := by
    have a := hD.total fun _ => 1
    have s1 : 0 ≤ S 1 0 0 := by
      have := (hS.mono 0 m.succ_pos).diag_nonneg (i := 0)
      rwa [zero_add, hS.zero, sub_zero] at this
    simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul, mul_one, Matrix.sub_apply, one_apply_eq] at a
    linarith
  unfold Access.outputLaw
  rw [integral_map mo.aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable]
  have is : Integrable (fun x : Access.Input 1 (m + 1) => ∑ j, x.2 j 0 ^ 2) (Access.inputs (m + 1) S) :=
    integrable_finsetSum _ fun j _ => (key j).1
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    ((is.const_mul (2 * (m + 1))).add (l2.integrable_sq.const_mul (2 * u ^ 2)))
    (Eventually.of_forall fun x => ?_)).trans ?_
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have a := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin (m + 1) => x.2 j 0)
    rw [Finset.card_univ, Fintype.card_fin] at a
    push_cast at a
    nlinarith [sq_nonneg (∑ j, x.2 j 0 - u * D x 0)]
  · rw [integral_add' (is.const_mul _) (l2.integrable_sq.const_mul _), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun j _ => (key j).1]
    have t : ∑ j : Fin (m + 1), ∫ x, x.2 j 0 ^ 2 ∂(Access.inputs (m + 1) S) = 1 := by
      rw [Finset.sum_congr rfl fun j _ => (key j).2,
        Fin.sum_univ_eq_sum_range (fun j => S (j + 1) 0 0 - S j 0 0),
        Finset.sum_range_sub (fun j => S j 0 0), hS.one, hS.zero]
      simp
    rw [t]
    have := mul_le_mul_of_nonneg_left bD (by positivity : 0 ≤ 2 * u ^ 2)
    linarith

/-- Bounds for the scores of splits pass to the closed region. -/
lemma split_region {B : ℝ} (h : ∀ ν ∈ Access.roundOutputs 1 m u, ∀ s : ℝ → ℝ, Measurable s →
      Rule ν (fun x => s (x 0)) → covar ν (fun x => s (x 0)) (fun x => x 0) ≤ B)
    {ν : Measure (Fin 1 → ℝ)} (hν : ν ∈ Access.roundRegion 1 m u) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} {Y : Ω → Fin 1 → ℝ} (hS : Rule P S)
    (mY : Measurable Y) (e : P.map Y = ν) : covar P S (fun ω => Y ω 0) ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨-, hν⟩ := hν
  obtain ⟨κ, hκ, near⟩ := hν (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨l, p⟩ := output_memLp hκ
  obtain ⟨s, ms, rs, le⟩ := covar_near hS mY l hε (by rwa [e])
  linarith [h κ hκ s ms rs]

/-- The scores of splits of the outputs are bounded. -/
lemma split_bound {ν : Measure (Fin 1 → ℝ)} (h : ν ∈ Access.roundOutputs 1 m u) {s : ℝ → ℝ}
    (rs : Rule ν (fun x => s (x 0))) :
    covar ν (fun x => s (x 0)) (fun x => x 0) ≤ 1 + (2 * (m + 1) + 2 * u ^ 2) := by
  obtain ⟨l, p⟩ := output_memLp h
  have a := output_square h
  have I0 : 0 ≤ ∫ x, x 0 ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have b := covar_close rs l (MemLp.zero' (p := 2) (μ := ν) (ε := ℝ)) (ε := 1 + (2 * (m + 1) + 2 * u ^ 2))
    (by positivity) (by simp only [sub_zero]; nlinarith)
  have c : covar ν (fun x => s (x 0)) (fun _ => (0 : ℝ)) = 0 := by simp [covar]
  rw [c] at b
  linarith

/-- Every split of a law in the region of `m` rounds has score at most `splitBest u m`. -/
lemma le_splitBest {ν : Measure (Fin 1 → ℝ)} (h : ν ∈ Access.roundRegion 1 m u) {s : ℝ → ℝ}
    (ms : Measurable s) (rs : Rule ν (fun x => s (x 0))) :
    covar ν (fun x => s (x 0)) (fun x => x 0) ≤ splitBest u m := by
  refine le_csSup ⟨1 + (2 * (m + 1) + 2 * u ^ 2), ?_⟩ ⟨ν, h, s, ms, rs, rfl⟩
  rintro v ⟨κ, hκ, s, ms, rs, rfl⟩
  have := hκ.1
  exact split_region (fun _ h _ _ r => split_bound h r) hκ rs measurable_id Measure.map_id

/-- Bounds for the outputs bound `splitBest u m`. -/
lemma splitBest_le {B : ℝ} (hB : 0 ≤ B) (h : ∀ ν ∈ Access.roundOutputs 1 m u, ∀ s : ℝ → ℝ, Measurable s →
      Rule ν (fun x => s (x 0)) → covar ν (fun x => s (x 0)) (fun x => x 0) ≤ B) : splitBest u m ≤ B := by
  refine Real.sSup_le ?_ hB
  rintro v ⟨κ, hκ, s, ms, rs, rfl⟩
  have := hκ.1
  exact split_region h hκ rs measurable_id Measure.map_id

end GaussianRounds
