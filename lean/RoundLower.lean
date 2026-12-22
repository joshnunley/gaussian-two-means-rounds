import RoundGain
import RoundSteady

/-! The lower bound for the absolute score. The displacement of the previous module becomes a member
of the region of the companion paper on projection access, whose laws are fitted by matrix products. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

section comap
variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {μ : Measure Ω}
  {μ' : Measure Ω'} {N : ℕ} {d : ℕ → ℝ≥0} {T : Ω' → Ω}

/-- A walk seen through a measure preserving map. -/
def Walk.comap (W : Walk μ N d) (hT : MeasurePreserving T μ' μ) : Walk μ' N d where
  G k := (W.G k).comap T
  mono i j hij := MeasurableSpace.comap_mono (W.mono hij)
  le k := (MeasurableSpace.comap_mono (W.le k)).trans hT.measurable.comap_le
  g k ω := W.g k (T ω)
  gm k hk := (W.gm k hk).comp (comap_measurable T)
  gl k hk := by
    have m := (W.gm k hk).mono (W.le _) le_rfl
    have a := congrArg (Measure.map (W.g k)) hT.map_eq
    rw [Measure.map_map m hT.measurable] at a
    exact a.trans (W.gl k hk)
  gi k hk := by
    have m := (W.gm k hk).mono (W.le _) le_rfl
    have a := (Indep_iff _ _ μ).1 (W.gi k hk)
    refine (Indep_iff _ _ μ').2 ?_
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    have ms : MeasurableSet (W.g k ⁻¹' s) := m hs
    have mt : MeasurableSet t := W.le k _ ht
    have b := a (W.g k ⁻¹' s) t ⟨s, hs, rfl⟩ ht
    have c1 := hT.measure_preimage (ms.inter mt).nullMeasurableSet
    have c2 := hT.measure_preimage ms.nullMeasurableSet
    have c3 := hT.measure_preimage mt.nullMeasurableSet
    rw [← c1, ← c2, ← c3] at b
    exact b

lemma Walk.comap_pos (W : Walk μ N d) (hT : MeasurePreserving T μ' μ) (k : ℕ) (ω : Ω') :
    (W.comap hT).pos k ω = W.pos k (T ω) := rfl

end comap

/-- The schedule with `n` equal steps in rank one. -/
def even (n : ℕ) (j : ℕ) : Matrix (Fin 1) (Fin 1) ℝ := ((j : ℝ) / n) • 1

lemma even_step (n j : ℕ) : even n (j + 1) - even n j = ((1 : ℝ) / n) • 1 := by
  unfold even; rw [← sub_smul]; congr 1; push_cast; ring

lemma even_schedule {n : ℕ} (hn : 0 < n) : Access.Schedule n (even n) where
  zero := by simp [even]
  one := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [even, div_self this, one_smul]
  mono j _ := by rw [even_step]; exact PosSemidef.one.smul (by positivity)

lemma even_law (n : ℕ) (j : ℕ) :
    MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (Access.gauss (even n (j + 1) - even n j))
      (gau (mesh n j)) := by
  have psd : (((1 : ℝ) / n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    PosSemidef.one.smul (by positivity)
  have mp := measurePreserving_eval_multivariateGaussian (μ := 0) psd (i := 0)
  refine ⟨measurable_pi_apply 0, ?_⟩
  rw [even_step, Access.gauss, Measure.map_map (measurable_pi_apply 0) (by fun_prop)]
  refine Eq.trans ?_ (mp.map_eq.trans ?_)
  · rfl
  · unfold gau
    congr 1
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity), mesh_coe]

/-- The increments of the prediction problem as numbers. -/
def nums (n : ℕ) (p : Access.Input 1 n) : Fin n → ℝ := fun i => p.2 i 0

lemma nums_law (n : ℕ) : MeasurePreserving (nums n) (Access.inputs n (even n)) (space n (mesh n)) := by
  have a := measurePreserving_pi (fun j : Fin n => Access.gauss (even n (j + 1) - even n j))
    (fun j : Fin n => gau (mesh n j)) fun j => even_law n j
  exact a.comp measurePreserving_snd

/-- The walk of the prediction problem. -/
def fed (n : ℕ) : Walk (Access.inputs n (even n)) n (mesh n) :=
  (canon n (mesh n)).comap (nums_law n)

lemma fed_le (n j : ℕ) : (fed n).G j ≤ Access.before 1 n j := by
  change ((MeasurableSpace.comap _ _).comap _) ≤ _
  rw [MeasurableSpace.comap_comp]
  have h : ((fun ω : Fin n → ℝ => fun i : {i : Fin n // i.1 < j} => ω i) ∘ nums n) =
      (fun q : unitInterval × ({i : Fin n // i.1 < j} → Fin 1 → ℝ) =>
        fun i : {i : Fin n // i.1 < j} => q.2 i 0) ∘
      fun p : Access.Input 1 n => (p.1, fun i : {i : Fin n // i.1 < j} => p.2 i) := rfl
  have m : Measurable fun q : unitInterval × ({i : Fin n // i.1 < j} → Fin 1 → ℝ) =>
      fun i : {i : Fin n // i.1 < j} => q.2 i 0 := by fun_prop
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono m.comap_le

variable {R : ℝ → ℝ} {u : ℝ}

/-- The walk is centered. -/
lemma pos_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {d : ℕ → ℝ≥0} (W : Walk μ N d) {k : ℕ} (hk : k ≤ N) : ∫ ω, W.pos k ω ∂μ = 0 := by
  unfold Walk.pos
  have m : ∀ i < N, Measurable (W.g i) := fun i hi => (W.gm i hi).mono (W.le _) le_rfl
  have l : ∀ i < N, Integrable (W.g i) μ := fun i hi => by
    have a : Integrable (fun x : ℝ => x) (μ.map (W.g i)) := by
      rw [W.gl i hi]; exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact (integrable_map_measure measurable_id.aestronglyMeasurable (m i hi).aemeasurable).1 a
  rw [integral_finsetSum _ fun i hi => l i ((Finset.mem_range.1 hi).trans_le hk)]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := (Finset.mem_range.1 hi).trans_le hk
  have a := integral_map (μ := μ) (m i hi').aemeasurable (f := fun x : ℝ => x)
    measurable_id.aestronglyMeasurable
  rw [← a, W.gl i hi']
  exact integral_id_gaussianReal

/-- **The region contains laws that nearly collect the optimal value**, with finitely many rounds. -/
theorem region_gain (h : Best u R) (hu : 0 < u)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∃ ν ∈ Access.roundOutputs 1 m u, MemLp (fun x : Fin 1 → ℝ => x 0) 2 ν ∧
      ∫ x, x 0 ∂ν = 0 ∧ total u R - ε ≤ ∫ x, |x 0| ∂ν := by
  obtain ⟨n, hn, key⟩ := gain h hu hc hε
  obtain ⟨U, C, hU, hC, hp, h2, h0, hv⟩ := key (fed n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set P := Access.inputs (m + 1) (even (m + 1))
  have mU : Measurable U := hU.mono ((fed (m + 1)).le _) le_rfl
  set D : Access.Input 1 (m + 1) → Fin 1 → ℝ := fun p _ => U p / u
  have mD : Measurable D := measurable_pi_iff.2 fun _ => mU.div_const u
  have lp : ∀ {q : Access.Input 1 (m + 1) → ℝ}, Measurable q → (∀ p, |q p| ≤ C) →
      MemLp (fun p (_ : Fin 1) => q p / u) 2 P := fun {q} hq hb =>
    MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_pi_iff.2 fun _ =>
      hq.div_const u)) (C / u) (Eventually.of_forall fun p => by
        have c0 : 0 ≤ C := (abs_nonneg _).trans (hb p)
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hu]
        exact div_le_div_of_nonneg_right (hb p) hu.le)
  have quad : ∀ (a : Fin 1 → ℝ) (c : ℝ), a ⬝ᵥ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ a = a 0 ^ 2 * c := by
    intro a c
    simp [dotProduct, Matrix.mulVec]; ring
  have scale : ∀ (a : Fin 1 → ℝ) (q : Access.Input 1 (m + 1) → ℝ) (c : ℝ),
      ∫ p, q p ^ 2 ∂P ≤ u ^ 2 * c → ∫ p, (a ⬝ᵥ fun _ => q p / u) ^ 2 ∂P ≤ a 0 ^ 2 * c := by
    intro a q c hq
    have e : ∀ p, (a ⬝ᵥ fun _ => q p / u) ^ 2 = a 0 ^ 2 / u ^ 2 * q p ^ 2 := fun p => by
      simp [dotProduct]; ring
    simp only [e]
    rw [integral_const_mul]
    calc a 0 ^ 2 / u ^ 2 * ∫ p, q p ^ 2 ∂P ≤ a 0 ^ 2 / u ^ 2 * (u ^ 2 * c) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = a 0 ^ 2 * c := by field_simp
  have rem : ∀ j : ℕ, 1 - even (m + 1) (j + 1) =
      (1 - ((j : ℝ) + 1) / (m + 1 : ℕ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun j => by
    unfold even; rw [sub_smul, one_smul]; push_cast; rfl
  have del : Access.Delayed (m + 1) (even (m + 1)) (1 - even (m + 1) 1) D := by
    refine ⟨mD, lp mU hC, fun a => ?_, fun j hj a => ?_⟩
    · have r := rem 0
      rw [zero_add] at r
      rw [r, quad]
      refine scale a U _ (h2.trans (le_of_eq ?_))
      simp
    · obtain ⟨p, mp, bp, ep⟩ := hp j hj
      rw [rem, quad]
      refine Access.delay_of_predictor (G := fun q _ => p q / u) (Access.before_le _ _ _)
        (lp mU hC) (lp (mp.mono ((fed (m + 1)).le _) le_rfl) bp)
        (@measurable_pi_lambda _ _ _ (_) _ _ fun _ =>
          (mp.mono (fed_le (m + 1) j) le_rfl).div_const u).stronglyMeasurable a ?_
      refine le_trans (le_of_eq ?_) (scale a (fun q => U q - p q) _ ep)
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      have e : (fun _ : Fin 1 => U q / u) - (fun _ => p q / u) = fun _ => (U q - p q) / u := by
        funext i; simp only [Pi.sub_apply]; ring
      exact congrArg (fun v => (a ⬝ᵥ v) ^ 2) e
  have out : ∀ p : Access.Input 1 (m + 1), (∑ j, p.2 j + u • D p) 0 =
      (fed (m + 1)).pos (m + 1) p + U p := fun p => by
    rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [D]
    rw [mul_div_cancel₀ _ hu.ne']
    congr 1
    change _ = ∑ i ∈ Finset.range (m + 1), (canon (m + 1) (mesh (m + 1))).g i (nums (m + 1) p)
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [canon, nums]
    rw [dif_pos i.2]
  have mo : Measurable fun p : Access.Input 1 (m + 1) => ∑ j, p.2 j + u • D p := by fun_prop
  refine ⟨m, _, ⟨even (m + 1), D, even_schedule m.succ_pos, del, rfl⟩, ?_, ?_, ?_⟩
  · unfold Access.outputLaw
    refine (memLp_map_measure_iff (measurable_pi_apply 0).aestronglyMeasurable mo.aemeasurable).2 ?_
    have e : (fun x : Fin 1 → ℝ => x 0) ∘ (fun p : Access.Input 1 (m + 1) => ∑ j, p.2 j + u • D p) =
        (fed (m + 1)).pos (m + 1) + U := funext out
    rw [e]
    exact (Walk.pos_memLp le_rfl).add (MemLp.of_bound mU.aestronglyMeasurable C
      (Eventually.of_forall hC))
  · unfold Access.outputLaw
    rw [integral_map mo.aemeasurable (measurable_pi_apply 0).aestronglyMeasurable]
    simp only [out]
    have mean : ∫ p, (fed (m + 1)).pos (m + 1) p ∂P = 0 := pos_mean _ le_rfl
    rw [integral_add ((Walk.pos_memLp le_rfl).integrable (by norm_num))
      (Integrable.of_bound mU.aestronglyMeasurable C (Eventually.of_forall hC)), mean, h0, add_zero]
  · unfold Access.outputLaw
    rw [integral_map mo.aemeasurable
      ((measurable_pi_apply 0).abs.aestronglyMeasurable)]
    simp only [out]
    exact hv

/-- The mean of a test with constant one moves by at most the quadratic Wasserstein distance. -/
theorem lip_near {φ : ℝ → ℝ} (hφ : Lip 1 φ) {μ ν : Measure (Fin 1 → ℝ)} (hν : MemLp (fun x : Fin 1 → ℝ => x 0) 2 ν)
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) (h : Access.W2 μ ν < ENNReal.ofReal ε) :
    ∫ x, φ (x 0) ∂ν - ε ≤ ∫ x, φ (x 0) ∂μ := by
  have cφ := hφ.short.cont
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
  have f1 : ∫ p, |f p| ∂γ ≤ ε := by
    have a : eLpNorm f 1 γ ≤ eLpNorm f 2 γ :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) mf.aestronglyMeasurable
    have b := integral_norm_eq_lintegral_enorm (μ := γ) mf.aestronglyMeasurable
    rw [← eLpNorm_one_eq_lintegral_enorm] at b
    simp only [Real.norm_eq_abs] at b
    rw [b]
    exact ENNReal.toReal_le_of_le_ofReal hε.le (a.trans n2.le)
  have m0 : AEStronglyMeasurable (fun x : Fin 1 → ℝ => φ (x 0)) (γ.map Prod.fst) :=
    (cφ.comp (continuous_apply 0)).aestronglyMeasurable
  have m0' : AEStronglyMeasurable (fun x : Fin 1 → ℝ => φ (x 0)) (γ.map Prod.snd) :=
    (cφ.comp (continuous_apply 0)).aestronglyMeasurable
  rw [← h1, ← h2, integral_map measurable_fst.aemeasurable m0,
    integral_map measurable_snd.aemeasurable m0']
  have i1 := Walk.short_int hφ.short l1
  have i2 := Walk.short_int hφ.short l2
  have i3 := (lf.integrable (by norm_num)).abs
  have s1 := integral_mono i2 (i1.add i3) fun p => by
    simp only [Pi.add_apply, f]
    have := (le_abs_self _).trans (hφ (p.2 0) (p.1 0))
    rw [abs_sub_comm (p.2 0)] at this
    linarith
  rw [integral_add' i1 i3] at s1
  linarith

/-- The absolute first moment moves by at most the quadratic Wasserstein distance. -/
theorem moment_near {μ ν : Measure (Fin 1 → ℝ)} (hν : MemLp (fun x : Fin 1 → ℝ => x 0) 2 ν)
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) (h : Access.W2 μ ν < ENNReal.ofReal ε) :
    ∫ x, |x 0| ∂ν - ε ≤ ∫ x, |x 0| ∂μ := lip_near lip_abs hν hε h

/-- The absolute score of a sample. -/
def absScore {n : ℕ} (Y : Matrix (Fin n) (Fin 1) ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i, |Y i 0|

lemma absScore_eq {n : ℕ} (Y : Matrix (Fin n) (Fin 1) ℝ) :
    absScore Y = ∫ x, |x 0| ∂(Access.rowLaw Y) := by
  have a := integral_map (μ := Access.unif n) (φ := fun i => (Y i : Fin 1 → ℝ))
    (measurable_of_countable _).aemeasurable (f := fun x : Fin 1 → ℝ => |x 0|)
    (measurable_pi_apply 0).abs.aestronglyMeasurable
  rw [Access.integral_unif] at a
  exact a.symm

lemma mean_eq {n : ℕ} (Y : Matrix (Fin n) (Fin 1) ℝ) :
    (n : ℝ)⁻¹ * ∑ i, Y i 0 = ∫ x, x 0 ∂(Access.rowLaw Y) := by
  have a := integral_map (μ := Access.unif n) (φ := fun i => (Y i : Fin 1 → ℝ))
    (measurable_of_countable _).aemeasurable (f := fun x : Fin 1 → ℝ => x 0)
    (measurable_pi_apply 0).aestronglyMeasurable
  rw [Access.integral_unif] at a
  exact a.symm

/-- **Attainment by matrix products.** For every accuracy some deterministic procedures with a fixed
number of rounds, one column per request, a stable direction and `O(n d)` operations reach the optimal
absolute score up to this accuracy, with nearly centered projections, with probability tending to
one. -/
theorem products_gain (h : Best u R) (hu : 0 < u)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {n d : ℕ → ℕ} (hg : Access.Growing n d u)
    (hd : ∀ k, 1 ≤ d k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : ∀ k, Access.Procedure Unit (n k) (d k) 1 1), Access.Stable m P ∧ Access.Quick m P ∧
      Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k))
        {X | absScore (X * (P k).output m () X) < total u R - ε ∨
          ε < |(n k : ℝ)⁻¹ * ∑ i, (X * (P k).output m () X) i 0|}) atTop (𝓝 0) := by
  obtain ⟨m, ν, hν, l2, h0, hv⟩ := region_gain h hu hc (half_pos hε)
  have pν := Access.roundOutputs_prob ν hν
  obtain ⟨P, sP, qP, hP⟩ := Access.rounds_stable hg hu hd
    (Access.subset_closureW2 Access.roundOutputs_prob hν) (half_pos hε)
  refine ⟨m, P, sP, qP, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun _ => bot_le) fun k => measure_mono fun X hX => ?_⟩
  rw [mem_ofPred_eq] at hX ⊢
  by_contra hw
  have a := moment_near l2 (half_pos hε) (not_le.1 hw)
  have b := lip_near (φ := fun x => x) (fun x y => by rw [one_mul]) l2 (half_pos hε) (not_le.1 hw)
  have c := lip_near (φ := fun x => -x) (fun x y => by
    rw [one_mul, ← abs_neg]; exact le_of_eq (congrArg abs (by ring))) l2 (half_pos hε) (not_le.1 hw)
  rw [Access.Procedure.fitted, ← absScore_eq] at a
  rw [integral_neg, integral_neg] at c
  rw [Access.Procedure.fitted, ← mean_eq] at b c
  rw [h0] at b c
  rcases hX with h | h
  · linarith
  · rcases lt_abs.1 h with h | h <;> linarith

end GaussianRounds

#print axioms GaussianRounds.products_gain
