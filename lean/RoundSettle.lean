import RoundReply
import RoundFollow
import RoundGuide

/-! Displacements that nearly attain the value end close to one feedback path moved by a fixed
amount away from zero, uniformly over the grid of prices. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

lemma abel_split (b P : ℕ → ℝ) (n : ℕ) :
    b 0 * P 0 + ∑ i ∈ Finset.range n, b i * (P (i + 1) - P i) =
      ∑ i ∈ Finset.range n, (b i - b (i + 1)) * P i + b n * P n +
        ∑ i ∈ Finset.range n, (b i - b (i + 1)) * (P (i + 1) - P i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; linarith

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
  {W : Walk μ N d} {S S' D : Ω → ℝ} {β : ℝ → ℝ} [IsProbabilityMeasure μ]

lemma l1_le {f : Ω → ℝ} (hf : MemLp f 2 μ) {r : ℝ} (hr : 0 ≤ r) (h : ∫ ω, f ω ^ 2 ∂μ ≤ r ^ 2) :
    ∫ ω, |f ω| ∂μ ≤ r := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hs : 0 < r + ε := by linarith
  have i1 : Integrable (fun ω => |f ω|) μ := (hf.integrable (by norm_num)).abs
  have a : ∫ ω, |f ω| ∂μ ≤ ∫ ω, (1 / (2 * (r + ε)) * f ω ^ 2 + (r + ε) / 2) ∂μ := by
    refine integral_mono i1 ((hf.integrable_sq.const_mul _).add (integrable_const _)) fun ω => ?_
    have e : 1 / (2 * (r + ε)) * f ω ^ 2 + (r + ε) / 2 - |f ω| =
        (|f ω| - (r + ε)) ^ 2 / (2 * (r + ε)) := by
      rw [← sq_abs (f ω)]; field_simp; ring
    have : 0 ≤ (|f ω| - (r + ε)) ^ 2 / (2 * (r + ε)) := by positivity
    simp only
    linarith
  rw [integral_add (hf.integrable_sq.const_mul _) (integrable_const _), integral_const_mul] at a
  simp only [integral_const, probReal_univ, one_smul] at a
  have b : 1 / (2 * (r + ε)) * ∫ ω, f ω ^ 2 ∂μ ≤ (r + ε) / 2 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The score of the sign of a displaced walk bounds the absolute moment, with the squared distance
from the displacement to the optimal answer to that sign as slack. -/
theorem abs_slack (hN : 0 < N) (hD : MemLp D 2 μ) (hm : Measurable[W.G N] D)
    (hβ : ∀ j, 0 < β (node N j)) (h0 : ∀ j, β (node N j) ≤ β (node N 0)) {δ : ℝ} (d0 : 0 ≤ δ)
    (hδ : ∀ j < N, β (node N j) ≤ β (node N (j + 1)) + δ) {S : Ω → ℝ}
    (eS : S = fun ω => sgn (W.pos N ω + D ω)) : W.Sign S ∧
      ∫ ω, |W.pos N ω + D ω| ∂μ + 1 / β (node N 0) *
        (∫ ω, (D ω - W.answer (fun j => β (node N j)) S ω) ^ 2 ∂μ) / 2 ≤
        W.score β S + W.cost (fun j => 1 / β (node N j)) D / 2 + δ / 2 := by
  have hS : W.Sign S := eS ▸ sgn_sign ((pos_meas le_rfl).add hm)
  refine ⟨hS, ?_⟩
  have iP : Integrable (W.pos N) μ := (pos_memLp le_rfl).integrable (by norm_num)
  have iD : Integrable D μ := hD.integrable (by norm_num)
  have a1 : ∫ ω, |W.pos N ω + D ω| ∂μ = ∫ ω, S ω * W.pos N ω ∂μ + ∫ ω, S ω * D ω ∂μ := by
    rw [← integral_add (sign_int hS iP) (sign_int hS iD)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [eS]
    rw [← mul_add, sgn_mul]
  have a2 := dual_gap (MemLp.of_bound hS.meas'.aestronglyMeasurable 1 (Eventually.of_forall hS.le))
    hS.meas hD hm (k := fun j => 1 / β (node N j)) (one_div_pos.2 (hβ 0)) fun j =>
      one_div_le_one_div_of_le (hβ j) (h0 j)
  simp only [one_div_one_div, power_sign hS] at a2
  have a3 : ∑ i ∈ Finset.range N, β (node N i) * (W.Gam S (i + 1) - W.Gam S i) ≤
      ∑ i ∈ Finset.range N, (β (node N (i + 1)) + δ) * (W.Gam S (i + 1) - W.Gam S i) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hδ i (Finset.mem_range.1 hi))
      (sub_nonneg.2 (Gam_mono hS i.le_succ))
  have a4 : ∑ i ∈ Finset.range N, (β (node N (i + 1)) + δ) * (W.Gam S (i + 1) - W.Gam S i) =
      ∑ i ∈ Finset.range N, β (node N (i + 1)) * (W.Gam S (i + 1) - W.Gam S i) +
        δ * (W.Gam S N - W.Gam S 0) := by
    rw [← Finset.sum_range_sub (W.Gam S), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have a5 : ∀ n, β (node N 0) * W.Gam S 0 +
      ∑ i ∈ Finset.range n, β (node N (i + 1)) * (W.Gam S (i + 1) - W.Gam S i) =
      ∑ i ∈ Finset.range n, (β (node N i) - β (node N (i + 1))) * W.Gam S i +
        β (node N n) * W.Gam S n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have gN := Gam_end hS hS.meas
  have a6 := a5 N
  rw [gN, node_end hN, mul_one] at a6
  have g0 := Gam_nonneg (W := W) S 0
  have a7 : δ * (W.Gam S N - W.Gam S 0) ≤ δ := by
    rw [gN]
    nlinarith
  rw [a1]
  unfold score load
  linarith

/-- The optimal answer to a sign is the drift of the path steered by its predictions, plus a fixed
multiple of the sign. -/
theorem answer_path (h : W.Sign S) {l b : ℕ → ℝ} (hl : ∀ j < N, l j * d j = b j - b (j + 1))
    {δ : ℝ} (hb : ∀ j, |b j - b (j + 1)| ≤ δ) :
    ∫ ω, |W.answer b S ω - (W.path l 0 (W.pred S) N ω - W.pos N ω + b N * S ω)| ∂μ ≤ 2 * δ := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (hb 0)
  have mS : MemLp S 2 μ := MemLp.of_bound h.meas'.aestronglyMeasurable 1 (Eventually.of_forall h.le)
  have M := mart_pred (W := W) mS
  set c : ℕ → ℝ := fun j => b j - b (j + 1) with hc
  have R := M.reply c
  have eN : μ[S|W.G N] = S := condExp_of_stronglyMeasurable (W.le N) h.meas.stronglyMeasurable
    (mS.integrable (by norm_num))
  have e : ∀ᵐ ω ∂μ, W.answer b S ω - (W.path l 0 (W.pred S) N ω - W.pos N ω + b N * S ω) =
      reply c (fun j => μ[S|W.G j]) N ω - c 0 * W.pred S 0 ω := by
    have q : ∀ᵐ ω ∂μ, ∀ j, W.pred S j ω = (μ[S|W.G j]) ω := ae_all_iff.2 fun j => pred_ae h j
    filter_upwards [q] with ω hω
    have a := abel_split b (fun j => (μ[S|W.G j]) ω) N
    simp only [answer, reply]
    rw [a, path_eq, eN]
    have a1 : ∑ i ∈ Finset.range N, l i * d i * W.pred S i ω =
        ∑ i ∈ Finset.range N, (b i - b (i + 1)) * (μ[S|W.G i]) ω :=
      Finset.sum_congr rfl fun i hi => by rw [hl i (Finset.mem_range.1 hi), hω i]
    rw [a1, hω 0]
    simp only [hc]
    ring
  rw [integral_congr_ae (e.mono fun ω hω => by simp only [hω] :
    (fun ω => |W.answer b S ω - (W.path l 0 (W.pred S) N ω - W.pos N ω + b N * S ω)|) =ᵐ[μ]
      fun ω => |reply c (fun j => μ[S|W.G j]) N ω - c 0 * W.pred S 0 ω|)]
  have i1 : Integrable (fun ω => |reply c (fun j => μ[S|W.G j]) N ω|) μ :=
    ((R.mem N).integrable (by norm_num)).abs
  have b1 : ∫ ω, |reply c (fun j => μ[S|W.G j]) N ω| ∂μ ≤ δ := by
    refine l1_le (R.mem N) δ0 ?_
    have := M.reply_sq hb N
    simp only [eN] at this
    refine this.trans (le_of_eq ?_)
    simp only [h.sq, integral_const, probReal_univ, one_smul, mul_one]
  have b2 : ∫ ω, |reply c (fun j => μ[S|W.G j]) N ω - c 0 * W.pred S 0 ω| ∂μ ≤
      ∫ ω, (|reply c (fun j => μ[S|W.G j]) N ω| + δ) ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
      (i1.add (integrable_const _)) (Eventually.of_forall fun ω => (abs_sub _ _).trans ?_)
    refine add_le_add le_rfl ?_
    rw [abs_mul]
    calc _ ≤ δ * 1 := mul_le_mul (hb 0) (pred_le S 0 ω) (abs_nonneg _) δ0
      _ = δ := mul_one _
  rw [integral_add i1 (integrable_const _)] at b2
  simp only [integral_const, probReal_univ, one_smul] at b2
  linarith

/-- Mean square distance of two signs. -/
lemma sign_sq (h : W.Sign S) (h' : W.Sign S') :
    ∫ ω, (S ω - S' ω) ^ 2 ∂μ = 4 * μ.real {ω | S ω ≠ S' ω} := by
  have ms : MeasurableSet {ω | S ω ≠ S' ω} := (measurableSet_eq_fun h.meas' h'.meas').compl
  rw [← smul_eq_mul, ← integral_indicator_one ms, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases hω : S ω = S' ω
  · have : ω ∉ {ω | S ω ≠ S' ω} := fun hc => hc hω
    simp only
    rw [indicator_of_notMem this, hω]; simp
  · have : ω ∈ {ω | S ω ≠ S' ω} := hω
    simp only
    rw [indicator_of_mem this]
    rcases h.val ω with a | a <;> rcases h'.val ω with b | b
    · exact absurd (a.trans b.symm) hω
    · rw [a, b]; norm_num
    · rw [a, b]; norm_num
    · exact absurd (a.trans b.symm) hω

end Walk

/-- Numbers attached to one grid of the interpolated price. -/
lemma chord_grid {β : ℝ → ℝ} (h : Cone β) (b1 : 0 < β 1) {K M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    (∀ j, 0 < chord β K (node (K * M) j)) ∧
    (∀ j, chord β K (node (K * M) j) ≤ chord β K (node (K * M) 0)) ∧
    chord β K (node (K * M) 0) = β 0 ∧ chord β K (node (K * M) (K * M)) = β 1 ∧
    (∀ j, |chord β K (node (K * M) j) - chord β K (node (K * M) (j + 1))| ≤ β 0 / M) ∧
    ∑ i ∈ Finset.range (K * M), slope β K (i / M) * (mesh (K * M) i : ℝ≥0) ≤ β 0 := by
  have hN : 0 < K * M := Nat.mul_pos hK hM
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have h0 : 0 ≤ β 0 := h.nonneg (left_mem_Icc.2 zero_le_one)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have e0 : chord β K (node (K * M) 0) = β 0 := by
    rw [node_zero, chord]; simp [node_zero]
  have e1 : chord β K (node (K * M) (K * M)) = β 1 := by
    rw [chord_node hK hM le_rfl, Nat.mul_div_cancel _ hM, node_end hK]
    have : ((K * M : ℕ) : ℝ) / (K * M) - (K : ℝ) / K = 0 := by push_cast; field_simp; ring
    rw [this]; ring
  have p : ∀ j, 0 < chord β K (node (K * M) j) := fun j =>
    (b1.trans_le (h.anti (node_mem _ _) m1 (node_mem _ _).2)).trans_le (chord_le h hK (node_mem _ _)).2
  refine ⟨p, fun j => ?_, e0, e1, fun j => ?_, ?_⟩
  · rw [e0]; exact (chord_le h hK (node_mem _ _)).1.trans (h.le_zero (node_mem _ _))
  · rcases lt_or_ge j (K * M) with hj | hj
    · rw [chord_step hK hM hj, abs_of_nonneg (mul_nonneg (slope_nonneg h K _) (by positivity)),
        mul_one_div, div_le_div_iff₀ (by exact_mod_cast hN) hM']
      have q1 := h.le_zero (node_mem K (j / M))
      have q2 := h.nonneg (node_mem K (j / M + 1))
      have : slope β K (j / M) ≤ K * β 0 := by unfold slope; gcongr; linarith
      push_cast
      nlinarith
    · rw [node_big hN hj, node_big hN (by omega), sub_self, abs_zero]; positivity
  · have : ∀ i ∈ Finset.range (K * M), slope β K (i / M) * ((mesh (K * M) i : ℝ≥0) : ℝ) =
        chord β K (node (K * M) i) - chord β K (node (K * M) (i + 1)) := fun i hi => by
      rw [chord_step hK hM (Finset.mem_range.1 hi), mesh_coe]
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub', e0, e1]
    linarith

/-- **Displacements that nearly attain the value end close to one path.** The tolerance `e` does not
depend on the grid. The path is steered by a feedback that increases with the position, and it ends
moved away from zero by the last price. -/
theorem settle {β : ℝ → ℝ} (h : Cone β) (b1 : 0 < β 1) {η : ℝ} (hη : 0 < η) : ∃ e > 0, ∀ K ≥ 2,
    ∃ M0 : ℕ, ∀ M ≥ M0, 0 < M → ∃ p : ℕ → ℝ → ℝ, (∀ k, Monotone (p k)) ∧ (∀ k x, |p k x| ≤ 1) ∧
      Guided β K M η p ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ (K * M) (mesh (K * M))) (D : Ω → ℝ), Measurable[W.G (K * M)] D → MemLp D 2 μ →
        level β K + W.cost (fun j => 1 / chord β K (node (K * M) j)) D / 2 - e ≤
          ∫ ω, |W.pos (K * M) ω + D ω| ∂μ →
        ∫ ω, |W.pos (K * M) ω + D ω - (W.feed (fun j => slope β K (j / M)) p (K * M) ω +
          β 1 * sgn (W.feed (fun j => slope β K (j / M)) p (K * M) ω))| ∂μ ≤ η := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have b0 : 0 < β 0 := b1.trans_le (h.le_zero (right_mem_Icc.2 zero_le_one))
  set ε₂ := (η / (8 * β 0)) ^ 2 with hε₂
  have ε₂0 : 0 < ε₂ := by positivity
  obtain ⟨e₁, he₁, hag⟩ := agree h ε₂0
  set Q := 2 * (2 * β 0 + 2) * β 0 ^ 2 + β 0 with hQ
  have Q0 : 0 < Q := by positivity
  set t := η / (8 * Q) with ht
  have t0 : 0 < t := by positivity
  set ε₃ := min (min e₁ (η * t / 16)) η with hε₃
  have ε₃0 : 0 < ε₃ := by positivity
  set e := min (e₁ / 2) ((η / 4) ^ 2 / (4 * β 0)) with he
  have e0 : 0 < e := by positivity
  refine ⟨e, e0, fun K hK => ?_⟩
  have hK0 : 0 < K := by omega
  obtain ⟨M₁, hM₁⟩ := hag K hK
  obtain ⟨M₂, hM₂⟩ := guide_reach h hK0 ε₃0
  obtain ⟨M₃, hM₃⟩ := exists_nat_gt (β 0 / min e (η / 8))
  refine ⟨max M₁ (max M₂ M₃), fun M hM hM0 => ?_⟩
  obtain ⟨p, hp, hb, gd, hr⟩ := hM₂ M (((le_max_left _ _).trans (le_max_right _ _)).trans hM) hM0
  refine ⟨p, hp, hb, gd.mono (min_le_right _ _), fun {Ω} _ {μ} _ W D hDm hD hv => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := chord_grid h b1 hK0 hM0
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hδ : β 0 / M ≤ min e (η / 8) := by
    have q : 0 < min e (η / 8) := by positivity
    rw [div_le_comm₀ hM' q]
    exact hM₃.le.trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hM)
  have hN : 0 < K * M := Nat.mul_pos hK0 hM0
  set l : ℕ → ℝ := fun j => slope β K (j / M) with hl
  have hl0 : ∀ j, 0 ≤ l j := fun j => slope_nonneg h K _
  -- the sign of the displaced walk
  obtain ⟨hS, s1⟩ := Walk.abs_slack (W := W) (β := chord β K) (δ := β 0 / M) hN hD hDm c1 c2
    (by positivity) (fun j _ => by linarith [(abs_le.1 (c5 j)).2]) rfl
  set S : Ω → ℝ := fun ω => sgn (W.pos (K * M) ω + D ω)
  have s2 := score_chord_le_level h hK0 hM0 W hS
  -- the reference path
  have hw := Walk.feed_control (W := W) (l := l) (fun k => (hp k).measurable) hb
  have eY : ∀ ω, W.path l 0 (fun k ω => p k (W.feed l p k ω)) (K * M) ω = W.feed l p (K * M) ω :=
    fun ω => Walk.feed_path _ ω
  set w : ℕ → Ω → ℝ := fun k ω => p k (W.feed l p k ω)
  set Y := W.feed l p (K * M)
  have hS' : W.Sign fun ω => sgn (Y ω) := by
    have := Walk.sgn_sign (Walk.path_meas (l := l) (y := 0) hw le_rfl)
    simpa only [eY] using this
  set S' : Ω → ℝ := fun ω => sgn (Y ω)
  have r1 := hr W
  have r2 : W.reward l (fun x => |x|) 0 w ≤ W.worth l S' := by
    have := Walk.worth_sgn (W := W) hl0 hw
    simpa only [eY] using this
  have r3 : W.score (chord β K) S' = W.worth l S' + β 1 / 2 := score_chord hK0 hM0 W
  have r4 := Walk.reward_pred (l := l) hS'
  have r5 : level β K = run (slope β K) (mesh K) (fun x => |x|) 0 K 0 + β 1 / 2 := rfl
  have hR := run_chord h hM0 (K := K)
  -- both signs agree
  have q1 : β 0 / M ≤ e := hδ.trans (min_le_left _ _)
  have q2 : β 0 / M ≤ η / 8 := hδ.trans (min_le_right _ _)
  have q3 : 0 ≤ 1 / β 0 * (∫ ω, (D ω - W.answer (fun j => chord β K (node (K * M) j)) S ω) ^ 2 ∂μ) := by
    have : 0 ≤ ∫ ω, (D ω - W.answer (fun j => chord β K (node (K * M) j)) S ω) ^ 2 ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    positivity
  rw [c3] at s1
  have e1' : e ≤ e₁ / 2 := min_le_left _ _
  have e3' : ε₃ ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have ag := hM₁ M ((le_max_left _ _).trans hM) hM0 W S S' hS hS' (by linarith)
    (by change _ ≤ _ at r1; linarith)
  have mS : MemLp S 2 μ :=
    MemLp.of_bound hS.meas'.aestronglyMeasurable 1 (Eventually.of_forall hS.le)
  have mS' : MemLp S' 2 μ :=
    MemLp.of_bound hS'.meas'.aestronglyMeasurable 1 (Eventually.of_forall hS'.le)
  set b : ℕ → ℝ := fun j => chord β K (node (K * M) j) with hbd
  have mA : ∀ {T : Ω → ℝ}, MemLp T 2 μ → MemLp (W.answer b T) 2 μ := fun hT =>
    ((Walk.mart_pred (W := W) hT).reply b).mem _
  -- first distance
  have d1 : ∫ ω, |D ω - W.answer b S ω| ∂μ ≤ η / 4 := by
    refine Walk.l1_le (hD.sub (mA mS)) (by positivity) ?_
    have : 1 / β 0 * (∫ ω, (D ω - W.answer b S ω) ^ 2 ∂μ) ≤ 4 * e := by linarith
    rw [one_div, inv_mul_le_iff₀ b0] at this
    refine this.trans ?_
    have : e ≤ (η / 4) ^ 2 / (4 * β 0) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- second distance
  have d2 : ∫ ω, |W.answer b S ω - W.answer b S' ω| ∂μ ≤ η / 4 := by
    refine Walk.l1_le ((mA mS).sub (mA mS')) (by positivity) ?_
    refine (Walk.answer_close mS hS.meas mS' hS'.meas (C := β 0) fun i => ?_).trans ?_
    · rw [abs_of_pos (c1 i)]; exact (c2 i).trans c3.le
    · rw [Walk.sign_sq hS hS']
      have : (η / 4) ^ 2 = β 0 ^ 2 * (4 * ε₂) := by rw [hε₂]; field_simp; ring
      rw [this]
      gcongr
  -- third distance
  have d3 := Walk.answer_path (l := l) (b := b) hS' (fun j hj => by
    simp only [hbd]; rw [chord_step hK0 hM0 hj, mesh_coe]) c5
  have d4 : ∫ ω, |W.path l 0 (W.pred S') (K * M) ω - W.path l 0 w (K * M) ω| ∂μ ≤ η / 4 := by
    obtain ⟨c, hc, hcC⟩ := curve h hK
    rw [← run_chord h hM0] at hc
    refine (Walk.ends_close hl0 (Walk.pred_control (W := W) S') hw hc hcC c6 t0).trans ?_
    have a1 : run l (mesh (K * M)) (fun x => |x|) 0 (K * M) 0 -
        W.reward l (fun x => |x|) 0 (W.pred S') ≤ ε₃ := by
      rw [show run l (mesh (K * M)) (fun x => |x|) 0 (K * M) = _ from hR]
      linarith
    have a2 : run l (mesh (K * M)) (fun x => |x|) 0 (K * M) 0 -
        W.reward l (fun x => |x|) 0 w ≤ ε₃ := by
      rw [show run l (mesh (K * M)) (fun x => |x|) 0 (K * M) = _ from hR]
      linarith
    have a3 : t * Q = η / 8 := by rw [ht]; field_simp
    have a4 : ε₃ ≤ η * t / 16 := (min_le_left _ _).trans (min_le_right _ _)
    have a5 : (ε₃ + ε₃) / t ≤ η / 8 := by rw [div_le_iff₀ t0]; linarith
    calc _ ≤ t * Q + (ε₃ + ε₃) / t := add_le_add le_rfl (by gcongr)
      _ ≤ η / 4 := by linarith
  -- together
  have iA : ∀ {T : Ω → ℝ}, MemLp T 2 μ → Integrable (W.answer b T) μ := fun hT =>
    (mA hT).integrable (by norm_num)
  have iD : Integrable D μ := hD.integrable (by norm_num)
  have iP : Integrable (W.path l 0 (W.pred S') (K * M)) μ :=
    Walk.path_int (Walk.pred_control S') le_rfl
  have iw : Integrable (W.path l 0 w (K * M)) μ := Walk.path_int hw le_rfl
  have ip : Integrable (W.pos (K * M)) μ := (Walk.pos_memLp le_rfl).integrable (by norm_num)
  have j1 : Integrable (fun ω => |D ω - W.answer b S ω|) μ := (iD.sub (iA mS)).abs
  have j2 : Integrable (fun ω => |W.answer b S ω - W.answer b S' ω|) μ :=
    ((iA mS).sub (iA mS')).abs
  have j3 : Integrable (fun ω => |W.answer b S' ω - (W.path l 0 (W.pred S') (K * M) ω -
      W.pos (K * M) ω + b (K * M) * S' ω)|) μ :=
    ((iA mS').sub ((iP.sub ip).add (hS'.int.const_mul (b (K * M))))).abs
  have j4 : Integrable (fun ω => |W.path l 0 (W.pred S') (K * M) ω -
    W.path l 0 w (K * M) ω|) μ := (iP.sub iw).abs
  have fin : ∫ ω, |W.pos (K * M) ω + D ω - (Y ω + β 1 * sgn (Y ω))| ∂μ ≤
      ∫ ω, (|D ω - W.answer b S ω| + |W.answer b S ω - W.answer b S' ω| +
        |W.answer b S' ω - (W.path l 0 (W.pred S') (K * M) ω - W.pos (K * M) ω +
          b (K * M) * S' ω)| +
        |W.path l 0 (W.pred S') (K * M) ω - W.path l 0 w (K * M) ω|) ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
      (((j1.add j2).add j3).add j4) (Eventually.of_forall fun ω => ?_)
    have e5 : b (K * M) = β 1 := c4
    simp only [eY, e5]
    have e6 : W.pos (K * M) ω + D ω - (Y ω + β 1 * sgn (Y ω)) = (D ω - W.answer b S ω) +
        (W.answer b S ω - W.answer b S' ω) + (W.answer b S' ω -
          (W.path l 0 (W.pred S') (K * M) ω - W.pos (K * M) ω + β 1 * S' ω)) +
        (W.path l 0 (W.pred S') (K * M) ω - Y ω) := by simp only [S']; ring
    rw [e6]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
      le_rfl)) le_rfl)
  refine fin.trans ?_
  have g1 : ∫ ω, (|D ω - W.answer b S ω| + |W.answer b S ω - W.answer b S' ω| +
        |W.answer b S' ω - (W.path l 0 (W.pred S') (K * M) ω - W.pos (K * M) ω +
          b (K * M) * S' ω)| +
        |W.path l 0 (W.pred S') (K * M) ω - W.path l 0 w (K * M) ω|) ∂μ =
      ∫ ω, |D ω - W.answer b S ω| ∂μ + ∫ ω, |W.answer b S ω - W.answer b S' ω| ∂μ +
      ∫ ω, |W.answer b S' ω - (W.path l 0 (W.pred S') (K * M) ω - W.pos (K * M) ω +
          b (K * M) * S' ω)| ∂μ +
      ∫ ω, |W.path l 0 (W.pred S') (K * M) ω - W.path l 0 w (K * M) ω| ∂μ := by
    have j12 : Integrable (fun ω => |D ω - W.answer b S ω| +
      |W.answer b S ω - W.answer b S' ω|) μ := j1.add j2
    have j123 : Integrable (fun ω => |D ω - W.answer b S ω| +
      |W.answer b S ω - W.answer b S' ω| +
      |W.answer b S' ω - (W.path l 0 (W.pred S') (K * M) ω - W.pos (K * M) ω +
          b (K * M) * S' ω)|) μ := j12.add j3
    rw [integral_add j123 j4, integral_add j12 j3, integral_add j1 j2]
  rw [g1]
  linarith

end GaussianRounds

#print axioms GaussianRounds.Walk.abs_slack
#print axioms GaussianRounds.Walk.answer_path
#print axioms GaussianRounds.settle
