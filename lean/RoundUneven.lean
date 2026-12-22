import RoundSkew
import RoundUpper

/-! Price tests for unequal groups. A displacement that meets the cost bound gains no more on the
end value `skew θ`, from a suitable starting point, than on the absolute value. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u θ : ℝ}

lemma skew_eq (θ y : ℝ) : (Real.cosh θ * sgn y - Real.sinh θ) * y = skew θ y := by
  rw [sub_mul, mul_assoc, Walk.sgn_mul]; rfl

lemma skew_ge_sign (θ y : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    (Real.cosh θ * s - Real.sinh θ) * y ≤ skew θ y := by
  have a : s * y ≤ |y| := (le_abs_self (s * y)).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg y) hs)
  have := mul_le_mul_of_nonneg_left a (Real.cosh_pos θ).le
  unfold skew; linarith

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
  {W : Walk μ N d} {S D : Ω → ℝ} {l : ℕ → ℝ} [IsProbabilityMeasure μ]

/-- The standardized sign. -/
def std (θ : ℝ) (S : Ω → ℝ) (ω : Ω) : ℝ := Real.cosh θ * S ω - Real.sinh θ

lemma pred_mean (h : W.Sign S) (k : ℕ) : ∫ ω, W.pred S k ω ∂μ = ∫ ω, S ω ∂μ := by
  rw [integral_congr_ae (pred_ae h k)]; exact integral_condExp (W.le k)

lemma std_sq (h : W.Sign S) (k : ℕ) : ∫ ω, std θ (W.pred S k) ω ^ 2 ∂μ =
    Real.cosh θ ^ 2 * W.Gam S k - 2 * Real.cosh θ * Real.sinh θ * ∫ ω, S ω ∂μ + Real.sinh θ ^ 2 := by
  have q : ∀ ω, std θ (W.pred S k) ω ^ 2 = Real.cosh θ ^ 2 * W.pred S k ω ^ 2 -
      2 * Real.cosh θ * Real.sinh θ * W.pred S k ω + Real.sinh θ ^ 2 := fun ω => by unfold std; ring
  simp only [q]
  have i1 := (pred_sq_i (W := W) S k).const_mul (Real.cosh θ ^ 2)
  have i2 := (pred_i (W := W) S k).const_mul (2 * Real.cosh θ * Real.sinh θ)
  have i3 : Integrable (fun ω => Real.cosh θ ^ 2 * W.pred S k ω ^ 2 -
      2 * Real.cosh θ * Real.sinh θ * W.pred S k ω) μ := i1.sub i2
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
    integral_const_mul, pred_mean h]
  simp [Gam]

lemma std_power (h : W.Sign S) (k : ℕ) : W.power (std θ S) k =
    ∫ ω, std θ (W.pred S k) ω ^ 2 ∂μ := by
  refine integral_congr_ae ?_
  have a := condExp_sub (h.int.const_mul (Real.cosh θ)) (integrable_const (Real.sinh θ)) (W.G k)
  have b := condExp_smul (μ := μ) (Real.cosh θ) S (W.G k)
  have c := condExp_const (μ := μ) (W.le k) (Real.sinh θ)
  filter_upwards [a, b, pred_ae h k] with ω h1 h2 h3
  have e : std θ S = (fun ω => Real.cosh θ * S ω) - fun _ => Real.sinh θ := rfl
  have e2 : (fun ω => Real.cosh θ * S ω) = Real.cosh θ • S := rfl
  rw [e, h1, Pi.sub_apply, c, e2, h2, Pi.smul_apply, smul_eq_mul, ← h3]; rfl

/-- The value collected by a standardized sign is at most the recursion with end value `skew θ`. -/
theorem std_le (h : W.Sign S) (hl : ∀ k, 0 ≤ l k) (y : ℝ) :
    ∫ ω, std θ S ω * W.pos N ω ∂μ + y * ∫ ω, std θ S ω ∂μ +
      ∑ i ∈ Finset.range N, l i * d i / 2 * ∫ ω, std θ (W.pred S i) ω ^ 2 ∂μ ≤
        run l d (skew θ) 0 N y := by
  set c := Real.cosh θ
  set r := Real.sinh θ
  have bd : ∀ x : ℝ, |x| ≤ 1 → |c * x - r| ≤ c + |r| := fun x hx => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.cosh_pos θ)]
    have := mul_le_mul_of_nonneg_left hx (Real.cosh_pos θ).le
    linarith
  have hw : W.Control fun k => std θ (W.pred S k) :=
    ⟨fun k _ => ((pred_meas S k).const_mul _).sub_const _, c + |r|, fun k _ ω => bd _ (pred_le S k ω)⟩
  have hs := (skew_lip θ).short
  have a := verify (l := l) (y := y) hw hl hs N 0 (by omega) (ζ := fun _ => 1)
    measurable_const (by simp) (by simp)
  simp only [one_mul, zero_add] at a
  have e0 : ∫ ω, run l d (skew θ) 0 N (W.path l y (fun k => std θ (W.pred S k)) 0 ω) ∂μ =
      run l d (skew θ) 0 N y := by simp [path]
  rw [e0, ← Finset.range_eq_Ico] at a
  have mT : Measurable (std θ S) := (h.meas'.const_mul _).sub_const _
  have bT : ∀ ω, ‖std θ S ω‖ ≤ c + |r| := fun ω => bd _ (h.le ω)
  have iT : Integrable (std θ S) μ :=
    Integrable.of_bound mT.aestronglyMeasurable _ (Eventually.of_forall bT)
  have ig : ∀ {F : Ω → ℝ}, Integrable F μ → Integrable (fun ω => std θ S ω * F ω) μ := fun hF =>
    hF.bdd_mul mT.aestronglyMeasurable (Eventually.of_forall bT)
  have ip : Integrable (W.pos N) μ := (pos_memLp le_rfl).integrable (by norm_num)
  have iw : ∀ i < N, Integrable (std θ (W.pred S i)) μ := fun i hi =>
    (control_memLp hw hi).integrable (by norm_num)
  have tw : ∀ i < N, ∫ ω, std θ S ω * std θ (W.pred S i) ω ∂μ =
      ∫ ω, std θ (W.pred S i) ω ^ 2 ∂μ := fun i hi => by
    have t := pred_test h (k := i) (ζ := std θ (W.pred S i)) (hw.meas i hi)
      (fun ω => bd _ (pred_le S i ω))
    have p1 : ∫ ω, std θ S ω * std θ (W.pred S i) ω ∂μ =
        c * ∫ ω, std θ (W.pred S i) ω * S ω ∂μ - r * ∫ ω, std θ (W.pred S i) ω ∂μ := by
      have i1 : Integrable (fun ω => std θ (W.pred S i) ω * S ω) μ :=
        (sign_int h (iw i hi)).congr (Eventually.of_forall fun ω => mul_comm _ _)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _)
        ((iw i hi).const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [std]; ring)
    have p2 : ∫ ω, std θ (W.pred S i) ω ^ 2 ∂μ =
        c * ∫ ω, std θ (W.pred S i) ω * W.pred S i ω ∂μ - r * ∫ ω, std θ (W.pred S i) ω ∂μ := by
      have i1 : Integrable (fun ω => std θ (W.pred S i) ω * W.pred S i ω) μ :=
        (pred_int (W := W) S i (iw i hi)).congr (Eventually.of_forall fun ω => mul_comm _ _)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _)
        ((iw i hi).const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [std]; ring)
    rw [p1, p2, t]
  have pe : ∀ ω, std θ S ω * W.path l y (fun k => std θ (W.pred S k)) N ω =
      (std θ S ω * W.pos N ω + y * std θ S ω) +
        ∑ i ∈ Finset.range N, l i * d i * (std θ S ω * std θ (W.pred S i) ω) := fun ω => by
    rw [path_eq, mul_add, mul_add, Finset.mul_sum]
    have : ∀ i, std θ S ω * (l i * d i * std θ (W.pred S i) ω) =
      l i * d i * (std θ S ω * std θ (W.pred S i) ω) := fun i => by ring
    simp only [this]; ring
  have i3 : ∀ i ∈ Finset.range N,
      Integrable (fun ω => l i * d i * (std θ S ω * std θ (W.pred S i) ω)) μ := fun i hi =>
    (ig (iw i (Finset.mem_range.1 hi))).const_mul _
  have i4 : Integrable (fun ω => std θ S ω * W.pos N ω + y * std θ S ω) μ :=
    (ig ip).add (iT.const_mul y)
  have b : ∫ ω, std θ S ω * W.path l y (fun k => std θ (W.pred S k)) N ω ∂μ ≤
      ∫ ω, skew θ (W.path l y (fun k => std θ (W.pred S k)) N ω) ∂μ :=
    integral_mono (ig (path_int hw le_rfl)) (short_int hs (path_memLp hw le_rfl)) fun ω =>
      skew_ge_sign θ _ (h.le ω)
  simp only [pe] at b
  rw [integral_add i4 (integrable_finsetSum _ i3), integral_add (ig ip) (iT.const_mul y),
    integral_const_mul, integral_finsetSum _ i3] at b
  have f : ∑ i ∈ Finset.range N, ∫ ω, l i * d i * (std θ S ω * std θ (W.pred S i) ω) ∂μ =
      2 * ∑ i ∈ Finset.range N, l i * d i / 2 * ∫ ω, std θ (W.pred S i) ω ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_const_mul, tw i (Finset.mem_range.1 hi)]; ring
  rw [f] at b
  linarith

/-- The skew score of a displacement against the recursion. -/
theorem skew_le_cost {β : ℝ → ℝ} (hN : 0 < N) (hD : MemLp D 2 μ) (hm : Measurable[W.G N] D)
    (hβ : ∀ j, 0 < β (node N j)) {δ : ℝ} (d0 : 0 ≤ δ)
    (hδ : ∀ j < N, β (node N j) ≤ β (node N (j + 1)) + δ) (hl : ∀ k, 0 ≤ l k)
    (hld : ∀ j < N, l j * d j = β (node N j) - β (node N (j + 1))) (y : ℝ) :
    ∫ ω, skew θ (W.pos N ω + D ω + (y + β 1 * Real.sinh θ)) ∂μ ≤ run l d (skew θ) 0 N y + β 1 / 2 +
      W.cost (fun j => 1 / β (node N j)) D / 2 + δ * Real.cosh θ ^ 2 / 2 := by
  set ξ := y + β 1 * Real.sinh θ with hξ
  set S : Ω → ℝ := fun ω => sgn (W.pos N ω + D ω + ξ)
  have hS : W.Sign S := sgn_sign (((pos_meas le_rfl).add hm).add_const ξ)
  have mT : Measurable (std θ S) := (hS.meas'.const_mul _).sub_const _
  have bT : ∀ ω, ‖std θ S ω‖ ≤ Real.cosh θ + |Real.sinh θ| := fun ω => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.cosh_pos θ)]
    have := mul_le_mul_of_nonneg_left (hS.le ω) (Real.cosh_pos θ).le
    linarith
  have lT : MemLp (std θ S) 2 μ := MemLp.of_bound mT.aestronglyMeasurable _ (Eventually.of_forall bT)
  have ig : ∀ {F : Ω → ℝ}, Integrable F μ → Integrable (fun ω => std θ S ω * F ω) μ := fun hF =>
    hF.bdd_mul mT.aestronglyMeasurable (Eventually.of_forall bT)
  have iP : Integrable (W.pos N) μ := (pos_memLp le_rfl).integrable (by norm_num)
  have iD : Integrable D μ := hD.integrable (by norm_num)
  have iT := lT.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have a1 : ∫ ω, skew θ (W.pos N ω + D ω + ξ) ∂μ =
      ∫ ω, std θ S ω * W.pos N ω ∂μ + ∫ ω, std θ S ω * D ω ∂μ + ξ * ∫ ω, std θ S ω ∂μ := by
    have i1 : Integrable (fun ω => std θ S ω * W.pos N ω + std θ S ω * D ω) μ := (ig iP).add (ig iD)
    rw [← integral_const_mul, ← integral_add (ig iP) (ig iD), ← integral_add i1 (iT.const_mul ξ)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← skew_eq]; simp only [std, S]; ring
  have a2 := dual_two (W := W) lT hD hm (k := fun j => 1 / β (node N j)) fun j =>
    one_div_pos.2 (hβ j)
  simp only [one_div_one_div] at a2
  set p : ℕ → ℝ := fun j => ∫ ω, std θ (W.pred S j) ω ^ 2 ∂μ with hp
  have pe : ∀ j, W.power (std θ S) j = p j := fun j => std_power hS j
  simp only [pe] at a2
  have pd : ∀ j, p (j + 1) - p j = Real.cosh θ ^ 2 * (W.Gam S (j + 1) - W.Gam S j) := fun j => by
    simp only [p]; rw [std_sq hS, std_sq hS]; ring
  have c2 : 0 ≤ Real.cosh θ ^ 2 := sq_nonneg _
  have pm : ∀ j, 0 ≤ p (j + 1) - p j := fun j => by
    rw [pd]; exact mul_nonneg c2 (sub_nonneg.2 (Gam_mono hS j.le_succ))
  have a3 : ∑ i ∈ Finset.range N, β (node N i) * (p (i + 1) - p i) ≤
      ∑ i ∈ Finset.range N, (β (node N (i + 1)) + δ) * (p (i + 1) - p i) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hδ i (Finset.mem_range.1 hi)) (pm i)
  have a4 : ∑ i ∈ Finset.range N, (β (node N (i + 1)) + δ) * (p (i + 1) - p i) =
      ∑ i ∈ Finset.range N, β (node N (i + 1)) * (p (i + 1) - p i) + δ * (p N - p 0) := by
    rw [← Finset.sum_range_sub p, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have a5 : ∀ n, β (node N 0) * p 0 + ∑ i ∈ Finset.range n, β (node N (i + 1)) * (p (i + 1) - p i) =
      ∑ i ∈ Finset.range n, (β (node N i) - β (node N (i + 1))) * p i + β (node N n) * p n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have a6 := a5 N
  rw [node_end hN] at a6
  have mean : ∫ ω, std θ S ω ∂μ = Real.cosh θ * ∫ ω, S ω ∂μ - Real.sinh θ := by
    unfold std
    rw [integral_sub (hS.int.const_mul _) (integrable_const _), integral_const_mul]; simp
  have gN := Gam_end hS hS.meas
  have cs := Real.cosh_sq θ
  have pN : p N = 1 - 2 * Real.sinh θ * ∫ ω, std θ S ω ∂μ := by
    simp only [p]; rw [std_sq hS, gN, mean]; linear_combination cs
  have g0 := Gam_nonneg (W := W) S 0
  have a7 : δ * (p N - p 0) ≤ δ * Real.cosh θ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ d0
    simp only [p]; rw [std_sq hS, std_sq hS, gN]
    nlinarith [mul_nonneg c2 g0]
  have a8 := std_le (W := W) (θ := θ) hS hl y
  have a9 : ∑ i ∈ Finset.range N, (β (node N i) - β (node N (i + 1))) * p i =
      2 * ∑ i ∈ Finset.range N, l i * d i / 2 * ∫ ω, std θ (W.pred S i) ω ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hld i (Finset.mem_range.1 hi)]; ring
  rw [pN] at a6
  rw [a1, hξ]
  linarith

end Walk

/-- The test `g` gains at most half the cost of a displacement above `v`, up to the budget, at one
admissible price and on one grid. -/
def Tested (u : ℝ) (g : ℝ → ℝ) (v : ℝ) : Prop := ∃ (β : ℝ → ℝ) (K : ℕ), Cone β ∧ 0 < β 1 ∧ 0 < K ∧
  ∃ M : ℕ, 0 < M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Walk μ (K * M) (mesh (K * M))) (D : Ω → ℝ), Measurable[W.G (K * M)] D → MemLp D 2 μ →
      ∫ ω, g (W.pos (K * M) ω + D ω) ∂μ + u ^ 2 / 2 * ∫ t in (0 : ℝ)..1, 1 / chord β K t ≤
        v + W.cost (fun j => 1 / chord β K (node (K * M) j)) D / 2

theorem abs_tested (hR : Rate R) (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tested u (fun x => |x|) (total u R + ε) := by
  obtain ⟨β, K, hβ, β1, hK, a4, M, hM, key⟩ := price_test.{0} hR hε
  refine ⟨β, K, hβ, β1, hK, M, hM, fun W D hDm hD => ?_⟩
  have a5 := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ u ^ 2 / 2)
  have := key W D hDm hD
  unfold total
  linarith

/-- Price tests from the recursion: if on fine grids some starting point has at most the symmetric
value less `η`, the test passes at `total u R - η`, up to any `ε`. -/
theorem skew_tested_at (hR : Rate R) (u : ℝ) {η : ℝ} (hη : ∀ K₀ : ℕ, ∃ L ≥ K₀, 0 < L ∧ ∃ y,
    run (slope R L) (mesh L) (skew θ) 0 L y ≤ run (slope R L) (mesh L) (fun x => |x|) 0 L 0 - η)
    {ε : ℝ} (hε : 0 < ε) : ∃ ξ, Tested u (fun x => skew θ (x + ξ)) (total u R - η + ε) := by
  have cone := hR.toCone
  set β : ℝ → ℝ := fun t => R t + ε / 4
  have hβ : Cone β := by
    have c : Cone fun _ : ℝ => ε / 4 := ⟨concaveOn_const _ (convex_Icc 0 1), fun _ _ _ _ _ => le_rfl,
      continuousOn_const, by positivity⟩
    exact cone.add c
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have β1 : 0 < β 1 := by have := cone.last; simp only [β]; linarith
  obtain ⟨K, hK⟩ := le_chord hβ (δ := ε / 4) (by positivity)
  obtain ⟨L, KL, hL, y, hy⟩ := hη K
  have sβ : slope β L = slope R L := by ext j; simp only [slope, β]; ring
  rw [← sβ] at hy
  have lo : ∀ t ∈ Icc (0 : ℝ) 1, R t ≤ chord β L t := fun t ht => by
    have := hK L KL hL t ht
    simp only [β] at this ⊢; linarith
  have ps : ∀ t ∈ Icc (0 : ℝ) 1, 0 < chord β L t := fun t ht =>
    (β1.trans_le (hβ.anti (node_mem _ _) m1 (node_mem _ _).2)).trans_le (chord_le hβ hL ht).2
  have a4 : ∫ t in (0 : ℝ)..1, 1 / chord β L t ≤ ∫ t in (0 : ℝ)..1, 1 / R t := by
    by_cases hc : IntervalIntegrable (fun t => 1 / chord β L t) volume 0 1
    · refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hc hR.inv fun t ht => ?_
      exact one_div_le_one_div_of_le (hR.pos t (Ioo_subset_Ico_self ht)) (lo t (Ioo_subset_Icc_self ht))
    · rw [intervalIntegral.integral_undef hc]
      have := inv_ge hR
      have p := hR.pos 0 ⟨le_rfl, one_pos⟩
      exact le_trans (by positivity) this
  have b0 : 0 ≤ β 0 := hβ.nonneg (left_mem_Icc.2 zero_le_one)
  have c0 : 0 < Real.cosh θ ^ 2 := by have := Real.cosh_pos θ; positivity
  set δ := ε / Real.cosh θ ^ 2 with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (β 0 / δ)
  refine ⟨y + chord β L 1 * Real.sinh θ, β, L, hβ, β1, hL, M + 1, M.succ_pos, ?_⟩
  obtain ⟨N, hNe⟩ : ∃ N, N = L * (M + 1) := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNe]; positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : chord β L 1 = β 1 := by
    have := chord_node (β := β) hL M.succ_pos (j := L * (M + 1)) le_rfl
    rw [node_end (Nat.mul_pos hL M.succ_pos), Nat.mul_div_cancel _ M.succ_pos, node_end hL] at this
    rw [this]
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have : ((L * (M + 1) : ℕ) : ℝ) / (L * (M + 1 : ℕ)) - (L : ℝ) / L = 0 := by push_cast; field_simp; ring
    rw [this]; ring
  have st : ∀ j < N, chord β L (node N j) - chord β L (node N (j + 1)) =
      slope β L (j / (M + 1)) * (1 / N) := fun j hj => by
    have a := chord_step (β := β) hL M.succ_pos (hNe ▸ hj)
    rwa [← hNe] at a
  have rs : run (fun j => slope β L (j / (M + 1))) (mesh N) (skew θ) 0 N =
      run (slope β L) (mesh L) (skew θ) 0 L := by
    have h1 := run_split (l := slope β L) (d := mesh L) (slope_nonneg hβ L) (skew_lip θ).short
      M.succ_pos L 0
    rw [zero_mul, ← hNe] at h1
    rw [← h1]
    congr 1
    ext j; rw [hNe]; simp [mesh, mul_comm, div_eq_mul_inv]
  rw [← hNe]
  intro Ω _ μ _ W D hDm hD
  have key := Walk.skew_le_cost (W := W) (θ := θ) (β := chord β L) (δ := δ)
    (l := fun j => slope β L (j / (M + 1))) hN hD hDm (fun j => ps _ (node_mem _ _)) δ0.le
    (fun j hj => by
      have b : slope β L (j / (M + 1)) * (1 / (N : ℕ)) ≤ δ := by
        have b1 : slope β L (j / (M + 1)) ≤ L * β 0 := by
          unfold slope
          have q1 := hβ.le_zero (node_mem L (j / (M + 1)))
          have q2 := hβ.nonneg (node_mem L (j / (M + 1) + 1))
          gcongr; linarith
        rw [mul_one_div, div_le_iff₀ hN']
        refine b1.trans ?_
        have b2 : β 0 ≤ δ * ((M : ℝ) + 1) := by
          rw [div_lt_iff₀ δ0] at hM; linarith
        have b3 : (N : ℝ) = L * ((M : ℝ) + 1) := by rw [hNe]; push_cast; ring
        rw [b3]
        have : (0 : ℝ) ≤ L := by positivity
        nlinarith
      linarith [st j hj])
    (fun j => slope_nonneg hβ L _) (fun j hj => by rw [st j hj, mesh_coe]) y
  rw [rs, e1] at key
  have k1 := level_le_value hβ hL
  have k2 := value_lip (β := β) cone (δ := ε / 4) fun t _ => le_rfl
  unfold level at k1
  have k3 : δ * Real.cosh θ ^ 2 = ε := by rw [hδ]; field_simp
  have a5 := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ u ^ 2 / 2)
  have ad : ∀ ω, W.pos N ω + D ω + (y + β 1 * Real.sinh θ) =
    W.pos N ω + D ω + (y + chord β L 1 * Real.sinh θ) := fun ω => by rw [e1]
  simp only [ad] at key
  rw [k3] at key
  unfold total
  linarith

theorem skew_tested (hR : Rate R) (u : ℝ) (hθ : 0 ≤ θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ, Tested u (fun x => skew θ (x + ξ)) (total u R + ε) := by
  have a := skew_tested_at (θ := θ) hR u (η := 0) (fun K₀ => ⟨K₀ + 1, by omega, K₀.succ_pos, by
    simpa only [sub_zero] using
      skew_min (slope_nonneg hR.toCone (K₀ + 1)) (mesh_ne K₀.succ_pos) K₀ 0 hθ⟩) hε
  rwa [sub_zero] at a

end GaussianRounds

#print axioms GaussianRounds.skew_tested
