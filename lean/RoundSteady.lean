import RoundBudget
import RoundCouple

/-! Procedures that attain every law of the region for `m` rounds and whose returned frame is
stable: on two correlated Gaussian matrices it is nearly the same once the correlation is near one. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

lemma Bound.mono {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {c c' : ℝ} (h : Bound A c) (h0 : 0 ≤ c)
    (hc : c ≤ c') : Bound A c' :=
  bound_of fun v => (h.1 v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hc 2) (dot_self_nonneg v))

section growing
variable {n d : ℕ → ℕ} {u : ℝ} (h : Growing n d u)
include h

lemma Growing.rows : Tendsto n atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  have h1 : ∀ᶠ k in atTop, max 1 ((|u| + 1) ^ 2) * (N : ℝ) ≤ d k :=
    (tendsto_natCast_atTop_atTop.comp h.large).eventually_ge_atTop _
  filter_upwards [h1, h.eventually one_pos 0] with k a b
  exact Plan.rows_grow (h.pos k) b.2 a

/-- Transcripts are good with probability tending to one, whatever the requests. -/
lemma Growing.good {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (N : ℕ)
    (q : ∀ k, ℕ → Query (Fin (n k)) (Fin (d k))) :
    Tendsto (fun k => noise (Fin (n k)) (Fin (d k)) {ξ | ¬Good (q k) N δ ξ}) atTop (𝓝 0) := by
  obtain ⟨κ, k0, D, hgood⟩ := good_event h0 h1 (le_max_left 1 ((|u| + 1) ^ 2))
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp h.large
  have a := ENNReal.tendsto_ofReal
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (big.const_mul_atTop k0))
  rw [ENNReal.ofReal_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h.eventually one_pos D, big.eventually_ge_atTop (N / κ)] with k b c
  exact hgood (n k) (d k) N b.1 (ratio_bound (h.pos k) le_rfl b.2)
    ((div_le_iff₀' k0).1 c) (q k)

/-- Gaussian matrices have bounded operator norm with probability tending to one. -/
lemma Growing.bounded : ∃ C : ℝ, 0 < C ∧ Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
    {X | ¬Bound X (C * √(n k))}) atTop (𝓝 0) := by
  set K : ℝ := max 1 ((|u| + 1) ^ 2) with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨Projection.Law.opConst K, by unfold Projection.Law.opConst; positivity, ?_⟩
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp h.rows
  have a := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp big)
  rw [ENNReal.ofReal_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h.eventually one_pos 0] with k b
  refine (measure_mono fun X hX => ?_).trans
    (Projection.Law.op_measure K0 (ratio_bound (h.pos k) le_rfl b.2))
  exact fun hO => hX (bound_op hO)

end growing

/-- A sequence of procedures with a stable frame. For independent Gaussian matrices `X` and `X'`,
the mean squared distance of the frames returned for `X` and for `ρ X + √(1 - ρ²) X'` tends to zero
when first the dimensions grow and then `ρ` increases to one. -/
def Stable {n d : ℕ → ℕ} {w r : ℕ} (m : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) w r) : Prop :=
  Tendsto (fun ρ : ℝ => limsup (fun k => ∫⁻ x, ENNReal.ofReal (gap ((P k).output m () x.1)
    ((P k).output m () (ρ • x.1 + √(1 - ρ ^ 2) • x.2)))
      ∂((gmat (Fin (n k)) (Fin (d k))).prod (gmat (Fin (n k)) (Fin (d k))))) atTop)
    (𝓝[<] 1) (𝓝 0)

namespace Plan
variable {r m w : ℕ} (p : Plan r m w) {n d : ℕ → ℕ} {u : ℝ}

/-- Seeds for which the row data are typical with probability tending to one, to an accuracy
tending to zero. -/
lemma good_seeds (h : Growing n d u) :
    ∃ (δ : ℕ → ℝ) (ω : ∀ k, Fin (n k) → unitInterval), Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun k => noise (Fin (n k)) (Fin (d k))
        {ξ | ¬p.Typical u (δ k) (data (ω k) ξ)}) atTop (𝓝 0) := by
  obtain ⟨x, hx⟩ := choose_sequence
    (A := fun k => {δ : ℝ // 0 < δ} × (Fin (n k) → unitInterval))
    (f := fun k a => ENNReal.ofReal a.1 + noise (Fin (n k)) (Fin (d k))
      {ξ | ¬p.Typical u a.1 (data a.2 ξ)}) (fun k => (⟨1, one_pos⟩, fun _ => 0)) fun η hη => by
    filter_upwards [((p.typical_prob u (half_pos hη)).comp h.rows).eventually_le_const
      (ENNReal.ofReal_pos.2 (half_pos hη))] with k hk
    have hT := p.measurableSet_typical u (η / 2) (h.pos k)
    have e : ∫⁻ ω, noise (Fin (n k)) (Fin (d k)) {ξ | ¬p.Typical u (η / 2) (data ω ξ)}
        ∂(seeds (n k)) = (Measure.pi fun _ : Fin (n k) => datum ((m + 1) * w))
          {x | ¬p.Typical u (η / 2) x} := by
      rw [← data_law ((m + 1) * w) (n k) (d k), Measure.map_apply (measurable_data _ _ _) hT,
        Measure.prod_apply (measurable_data _ _ _ hT)]
      rfl
    obtain ⟨ω, hω⟩ := exists_le_lintegral (μ := seeds (n k))
      (measurable_measure_prodMk_left (ν := noise (Fin (n k)) (Fin (d k)))
        (measurable_data _ (n k) (d k) hT)).aemeasurable
    refine ⟨(⟨η / 2, half_pos hη⟩, ω), ?_⟩
    calc ENNReal.ofReal (η / 2) + noise (Fin (n k)) (Fin (d k))
          {ξ | ¬p.Typical u (η / 2) (data ω ξ)} ≤
          ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
          add_le_add le_rfl (hω.trans (e.le.trans hk))
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine ⟨fun k => (x k).1, fun k => (x k).2, ?_, ?_⟩
  · have a : Tendsto (fun k => ENNReal.ofReal (x k).1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => bot_le)
        fun k => le_self_add
    have b := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp a
    rw [ENNReal.toReal_zero] at b
    exact b.congr fun k => ENNReal.toReal_ofReal (x k).1.2.le
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => bot_le)
      fun k => le_add_self

/-- One dimension at a time: the mean change of the frame between two correlated matrices is small
up to the probability of an atypical transcript or a large operator norm. -/
lemma change_mean {n d : ℕ} (ω : Fin n → unitInterval) {u C δ δ' η ρ : ℝ} (hC : 0 < C)
    (hρ : (|ρ - 1| + |√(1 - ρ ^ 2)|) * C ≤ δ)
    (hout : ∀ ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ), Good (p.machine ω) ((m + 1) * w) δ ξ →
      p.Typical u δ' (data ω ξ) → ∀ X Y : Matrix (Fin n) (Fin d) ℝ,
      (∀ k < (m + 1) * w, p.dirs ω X k = (lft (p.machine ω) ξ k, rgt (p.machine ω) ξ k)) →
      (∀ k < (m + 1) * w, X *ᵥ rgt (p.machine ω) ξ k = img (p.machine ω) ξ k) →
      Bound X (C * √n) → Bound (Y - X) (δ * √n) →
      gap (p.finish fun k => (p.dirs ω Y k).2) (p.finish fun k => (p.dirs ω X k).2) ≤ η)
    (P : Procedure Unit n d r r)
    (hP : ∀ X, P.output m () X = p.finish fun k => (p.dirs ω X k).2) :
    ∫⁻ x, ENNReal.ofReal (gap (P.output m () x.1)
        (P.output m () (ρ • x.1 + √(1 - ρ ^ 2) • x.2)))
      ∂((gmat (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))) ≤
      ENNReal.ofReal η + ENNReal.ofReal (4 * r) *
        (noise (Fin n) (Fin d) {ξ | ¬Good (p.machine ω) ((m + 1) * w) δ ξ} +
          noise (Fin n) (Fin d) {ξ | ¬p.Typical u δ' (data ω ξ)} +
          gmat (Fin n) (Fin d) {X | ¬Bound X (C * √n)} +
          gmat (Fin n) (Fin d) {X | ¬Bound X (C * √n)}) := by
  set μ := gmat (Fin n) (Fin d) with hμ
  set a := noise (Fin n) (Fin d) {ξ | ¬Good (p.machine ω) ((m + 1) * w) δ ξ} +
    noise (Fin n) (Fin d) {ξ | ¬p.Typical u δ' (data ω ξ)} + μ {X | ¬Bound X (C * √n)} with ha
  have hO : Measurable fun X : Matrix (Fin n) (Fin d) ℝ => P.output m () X :=
    P.measurable_output m measurable_const measurable_id
  have hF : Measurable fun x : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ =>
      ρ • x.1 + √(1 - ρ ^ 2) • x.2 := by
    refine measurable_matrix fun i j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((measurable_entry measurable_fst i j).const_mul _).add
      ((measurable_entry measurable_snd i j).const_mul _)
  let E : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ) :=
    {x | η < gap (P.output m () (ρ • x.1 + √(1 - ρ ^ 2) • x.2)) (P.output m () x.1)}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_gap (hO.comp hF) (hO.comp measurable_fst))
  have step : ∀ X', Bound X' (C * √n) → μ ((fun X => (X, X')) ⁻¹' E) ≤ a := by
    intro X' hX'
    have h1 := p.change_le ω hout (F := fun X => ρ • X + √(1 - ρ ^ 2) • X')
      (hF.comp (measurable_id.prodMk measurable_const)) fun X hX => by
        have e : ρ • X + √(1 - ρ ^ 2) • X' - X = (ρ - 1) • X + √(1 - ρ ^ 2) • X' := by
          rw [sub_smul, one_smul]; abel
        rw [e]
        refine (hX.combine hX' _ _).mono (by positivity) ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
    refine le_trans (le_of_eq ?_) h1
    simp only [← hP]
    rfl
  have total : (μ.prod μ) E ≤ a + μ {X | ¬Bound X (C * √n)} := by
    rw [Measure.prod_apply_symm hE]
    calc ∫⁻ X', μ ((fun X => (X, X')) ⁻¹' E) ∂μ ≤
        ∫⁻ X', (a + (toMeasurable μ {X | ¬Bound X (C * √n)}).indicator 1 X') ∂μ := by
          refine lintegral_mono fun X' => ?_
          by_cases h : X' ∈ toMeasurable μ {X | ¬Bound X (C * √n)}
          · rw [Set.indicator_of_mem h]
            exact prob_le_one.trans le_add_self
          · rw [Set.indicator_of_notMem h, add_zero]
            exact step X' (not_not.1 fun h' => h (subset_toMeasurable _ _ h'))
      _ = a + μ {X | ¬Bound X (C * √n)} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal η + E.indicator (fun _ => ENNReal.ofReal (4 * r)) x)
        ∂(μ.prod μ) := by
        refine lintegral_mono fun x => ?_
        by_cases h : x ∈ E
        · rw [Set.indicator_of_mem h]
          exact (ENNReal.ofReal_le_ofReal (gap_le (P.orth _) (P.orth _))).trans le_add_self
        · rw [Set.indicator_of_notMem h, add_zero, gap_comm]
          exact ENNReal.ofReal_le_ofReal (not_lt.1 h)
    _ = ENNReal.ofReal η + ENNReal.ofReal (4 * r) * (μ.prod μ) E := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const hE]
    _ ≤ _ := by gcongr

/-- The algorithm of a plan with good seeds is stable. -/
theorem plan_stable (h : Growing n d u) (hu : 0 < u) {δ : ℕ → ℝ}
    {ω : ∀ k, Fin (n k) → unitInterval} (hδ : Tendsto δ atTop (𝓝 0))
    (hω : Tendsto (fun k => noise (Fin (n k)) (Fin (d k))
      {ξ | ¬p.Typical u (δ k) (data (ω k) ξ)}) atTop (𝓝 0))
    (P : ∀ k, Procedure Unit (n k) (d k) r r)
    (hP : ∀ k X, (P k).output m () X = p.finish fun l => (p.dirs (ω k) X l).2) :
    Stable m P := by
  have key : ∀ η > (0 : ℝ), ∀ᶠ ρ in 𝓝[<] (1 : ℝ), limsup (fun k => ∫⁻ x, ENNReal.ofReal
      (gap ((P k).output m () x.1) ((P k).output m () (ρ • x.1 + √(1 - ρ ^ 2) • x.2)))
      ∂((gmat (Fin (n k)) (Fin (d k))).prod (gmat (Fin (n k)) (Fin (d k))))) atTop ≤
        ENNReal.ofReal η := by
    intro η hη
    obtain ⟨C, C0, hC⟩ := h.bounded
    obtain ⟨γ, g0, g1, hout⟩ := p.output_steady hu C (half_pos hη)
    have hρ : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), (|ρ - 1| + |√(1 - ρ ^ 2)|) * C ≤ γ := by
      have c : Continuous fun ρ : ℝ => (|ρ - 1| + |√(1 - ρ ^ 2)|) * C := by fun_prop
      have c1 := c.tendsto 1
      simp only [sub_self, abs_zero, one_pow, Real.sqrt_zero, add_zero, zero_mul] at c1
      exact (c1.eventually_le_const g0).filter_mono nhdsWithin_le_nhds
    filter_upwards [hρ] with ρ hρ
    have lim : Tendsto (fun k => ENNReal.ofReal (4 * r) *
        (noise (Fin (n k)) (Fin (d k)) {ξ | ¬Good (p.machine (ω k)) ((m + 1) * w) γ ξ} +
          noise (Fin (n k)) (Fin (d k)) {ξ | ¬p.Typical u (δ k) (data (ω k) ξ)} +
          gmat (Fin (n k)) (Fin (d k)) {X | ¬Bound X (C * √(n k))} +
          gmat (Fin (n k)) (Fin (d k)) {X | ¬Bound X (C * √(n k))})) atTop (𝓝 0) := by
      have a := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (4 * r))
        ((((h.good g0 g1 ((m + 1) * w) fun k => p.machine (ω k)).add hω).add hC).add hC)
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using a
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [lim.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hη)),
      h.eventually g0 ⌈γ⁻¹⌉₊, hδ.eventually_le_const g0] with k a b c
    have e := p.change_mean (ω k) C0 hρ (fun ξ hG hT => hout (n k) (d k) (h.pos k)
      ((Nat.le_ceil _).trans (by exact_mod_cast b.1)) b.2 (ω k) ξ hG (hT.mono c)) (P k) (hP k)
    calc _ ≤ _ := e
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by gcongr
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ∞ with rfl | h'
  · exact Eventually.of_forall fun _ => le_top
  · filter_upwards [key ε.toReal (ENNReal.toReal_pos hε.ne' h')] with ρ a
    rwa [ENNReal.ofReal_toReal h'] at a

end Plan

/-- Every law of the region for `m` rounds is fitted to any fixed accuracy, with probability tending
to one, by deterministic procedures with `m` rounds, `r` columns per request, a stable frame, and a number of operations of the
order of the number of entries of the matrix. -/
theorem rounds_stable {r : ℕ} {u : ℝ} {n d : ℕ → ℕ} (h : Growing n d u) (hu : 0 < u)
    (hr : ∀ k, r ≤ d k) {m : ℕ} {ν : Measure (Fin r → ℝ)} (hν : ν ∈ roundRegion r m u) {ε : ℝ}
    (hε : 0 < ε) : ∃ P : ∀ k, Procedure Unit (n k) (d k) r r, Stable m P ∧ Quick m P ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ENNReal.ofReal ε ≤ W2 ((P k).fitted m ((), X)) ν}) atTop (𝓝 0) := by
  obtain ⟨hνP, hν⟩ := hν
  obtain ⟨ν', h1, h2⟩ := hν (ENNReal.ofReal (ε / 4)) (by simpa using by positivity)
  have hν' := roundOutputs_prob ν' h1
  obtain ⟨w, p, hw, ⟨q⟩, h3⟩ := plan_exists h1 (by positivity : 0 < ε / 4)
  obtain ⟨δ, ω, hδ, hω⟩ := p.good_seeds h
  have hlaw : IsProbabilityMeasure (p.law u) :=
    Measure.isProbabilityMeasure_map (p.measurable_row u).aemeasurable
  let P : ∀ k, Procedure Unit (n k) (d k) r r := fun k => (q.procedure (n k) (hr k)).fix (ω k)
  have hP : ∀ k X, (P k).output m () X = (p.procedure (n k) (hr k)).output m (ω k) X := by
    intro k X
    rw [← q.output_eq]
    change ((q.procedure (n k) (hr k)).fix (ω k)).frame
      ((), ((q.procedure (n k) (hr k)).fix (ω k)).replies () X m) = _
    rw [Procedure.fix_replies]
    rfl
  refine ⟨P, p.plan_stable h hu hδ hω P fun k X => by rw [hP, p.output_eq],
    p.plan_cheap (fun k => h.pos k) ω P fun k X => by rw [hP, p.output_eq], ?_⟩
  obtain ⟨γ, g0, g1, hout⟩ := p.output_uniform u (show 0 < (ε / 2 / 4) ^ 2 by positivity)
  have lim := (h.good g0 g1 ((m + 1) * w) fun k => p.machine (ω k)).add hω
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h.eventually g0 ⌈γ⁻¹⌉₊, hδ.eventually_le_const g0,
    hδ.eventually_le_const (show 0 < ε / 2 / 4 by positivity)] with k b c c'
  refine (measure_mono fun X hX => ?_).trans
    (p.fail_le (h.pos k) (hr k) (ω k) (half_pos hε) c' fun ξ hG hT => hout (n k) (d k) (h.pos k)
      ((Nat.le_ceil _).trans (by exact_mod_cast b.1)) b.2 (ω k) ξ hG (hT.mono c))
  have e1 : (P k).fitted m ((), X) = (p.procedure (n k) (hr k)).fitted m (ω k, X) := by
    unfold Procedure.fitted
    rw [hP]
  rw [Set.mem_ofPred_eq, e1] at hX
  rw [Set.mem_ofPred_eq]
  by_contra h7
  refine absurd hX (not_le.2 ?_)
  calc W2 ((p.procedure (n k) (hr k)).fitted m (ω k, X)) ν ≤
        W2 ((p.procedure (n k) (hr k)).fitted m (ω k, X)) (p.law u) +
          (W2 (p.law u) ν' + W2 ν' ν) :=
        (W2_triangle _ (p.law u) _).trans (add_le_add le_rfl (W2_triangle _ ν' _))
    _ < ENNReal.ofReal (ε / 2) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := by
        rw [W2_symm ν' ν]
        exact ENNReal.add_lt_add (not_le.1 h7)
          (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3) h3 h2)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end Access

#print axioms Access.rounds_stable
