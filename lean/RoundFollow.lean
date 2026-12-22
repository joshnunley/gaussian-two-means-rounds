import RoundRate
import Mathlib.Topology.Order.LiminfLimsup

/-! At a fixed price all nearly optimal signs share one limiting curve of mean square predictions. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {β : ℝ → ℝ}

lemma even_slope {f s c : ℝ → ℝ} (h : Fine f s c) (he : ∀ x, f (-x) = f x) : s 0 = 0 := by
  have h1 := h.ders 0
  have h2 : HasDerivAt (fun x => f (-x)) (-s 0) 0 := by
    have h3 : HasDerivAt f (s 0) (-0) := by rwa [neg_zero]
    refine (h3.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv ?_
    ring
  simp only [he] at h2
  have := h1.unique h2
  linarith

/-- Curvature of the recursion at time zero, uniformly over grids. -/
lemma curve (h : Cone β) {K : ℕ} (hK : 2 ≤ K) : ∃ c,
    Fine (run (slope β K) (mesh K) (fun x => |x|) 0 K)
      (pull (slope β K) (mesh K) (fun x => |x|) sgn 0 K) c ∧ ∀ x, c x ≤ 2 * β 0 + 2 := by
  have h0 := h.nonneg (left_mem_Icc.2 zero_le_one)
  obtain ⟨c, hc, hb⟩ := left_fine (l := slope β K) (d := 1 / (K : ℝ≥0)) (slope_nonneg h K)
    (mesh_ne (by omega : 0 < K) 0) (L := 2 * β 0) (k := 0) (n := K / 2)
    (fun i _ hi => slope_half h (by omega)) (by omega) (K - K / 2 - 1)
  have e : K / 2 + (K - K / 2 - 1 + 1) = K := by omega
  rw [e] at hc
  refine ⟨c, hc, fun x => (hb x).trans (add_le_add le_rfl ?_)⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h1 : (1 : ℝ) / 4 ≤ (K / 2 : ℕ) * ((1 / (K : ℝ≥0) : ℝ≥0) : ℝ) := by
    have h2 : (K : ℝ) ≤ 4 * (K / 2 : ℕ) := by exact_mod_cast (by omega : K ≤ 4 * (K / 2))
    push_cast
    rw [mul_one_div, le_div_iff₀ hK']
    linarith
  have h3 : (1 : ℝ) / 2 ≤ √((K / 2 : ℕ) * ((1 / (K : ℝ≥0) : ℝ≥0) : ℝ)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Nearly optimal signs for the interpolated price agree, with a tolerance that does not depend on
the grid. -/
theorem agree (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ e > 0, ∀ K ≥ 2, ∃ M0 : ℕ, ∀ M ≥ M0, 0 < M →
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (W : Walk μ (K * M) (mesh (K * M))) (S S' : Ω → ℝ), W.Sign S → W.Sign S' →
      level β K - W.score (chord β K) S ≤ e → level β K - W.score (chord β K) S' ≤ e →
      μ.real {ω | S ω ≠ S' ω} ≤ ε := by
  have h0 := h.nonneg (left_mem_Icc.2 zero_le_one)
  set C := 2 * β 0 + 2
  set D := 2 * C * β 0 ^ 2 + β 0
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ D := by positivity
  set η := ε / 9 with hη
  have hη0 : 0 < η := by positivity
  set t := ε * η / (12 * (D + 1)) with ht
  have ht0 : 0 < t := by positivity
  set e := min (ε * η / 3) (ε * (t * η) / 24)
  have he0 : 0 < e := by positivity
  refine ⟨e, he0, fun K hK => ?_⟩
  have hK0 : 0 < K := by omega
  obtain ⟨M0, hM0⟩ := reach hK0 (slope_nonneg h K) he0
  refine ⟨M0, fun M hM hM1 Ω _ μ _ W S S' hS hS' h1 h2 => ?_⟩
  obtain ⟨p, hp, hb, hr⟩ := hM0 M hM hM1
  obtain ⟨c, hc, hcC⟩ := curve h hK
  have hl : ∀ j, 0 ≤ slope β K (j / M) := fun j => slope_nonneg h K _
  have hN : 0 < K * M := Nat.mul_pos hK0 hM1
  have hw := Walk.feed_control (W := W) (l := fun j => slope β K (j / M))
    (fun k => (hp k).measurable) hb
  rw [← run_chord h hM1] at hc
  have hsp := Walk.feed_spread (W := W) (l := fun j => slope β K (j / M)) hl (mesh_ne hN) hp le_rfl
  have e1 : ∑ i ∈ Finset.range (K * M), mesh (K * M) i = 1 := by
    have : ((K * M : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div, div_self this]
  rw [e1] at hsp
  have e2 : Walk.feed W (fun j => slope β K (j / M)) p (K * M) =
      W.path (fun j => slope β K (j / M)) 0
        (fun k ω => p k (W.feed (fun j => slope β K (j / M)) p k ω)) (K * M) := by
    ext ω; rw [Walk.feed_path]
  rw [e2] at hsp
  have hG : ∑ i ∈ Finset.range (K * M), slope β K (i / M) * (mesh (K * M) i : ℝ≥0) ≤ β 0 := by
    have : ∀ i ∈ Finset.range (K * M), slope β K (i / M) * ((mesh (K * M) i : ℝ≥0) : ℝ) =
        chord β K (node (K * M) i) - chord β K (node (K * M) (i + 1)) := fun i hi => by
      rw [chord_step hK0 hM1 (Finset.mem_range.1 hi), mesh_coe]
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub', node_zero, node_end hN]
    have a1 := (chord_le h hK0 (left_mem_Icc.2 zero_le_one)).1
    have a2 := (chord_le h hK0 (right_mem_Icc.2 zero_le_one)).2
    have a3 := h.nonneg (node_mem K (⌊(1 : ℝ) * K⌋₊ + 1))
    linarith
  have hr' := hr W
  rw [← run_chord h hM1] at hr'
  rw [score_chord hK0 hM1, level, ← run_chord h hM1] at h1 h2
  have key := Walk.signs_agree hl hS hS' hw hc hcC hG hsp (by linarith) (e := e) (by linarith)
    (by linarith) ht0 hη0
  refine key.trans ?_
  have b1 : e / η ≤ ε / 3 := by
    rw [div_le_iff₀ hη0]
    exact (min_le_left _ _).trans (le_of_eq (by ring))
  have b2 : 2 * e / t ≤ ε * η / 12 := by
    rw [div_le_iff₀ ht0]
    have := min_le_right (ε * η / 3) (ε * (t * η) / 24)
    linarith
  have b3 : t * D ≤ ε * η / 12 := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ ε * η := by positivity
    nlinarith
  have b4 : 2 * (t * D + 2 * e / t) / η ≤ ε / 3 := by
    rw [div_le_iff₀ hη0]; linarith
  have b5 : 3 * η = ε / 3 := by rw [hη]; ring
  linarith

/-- Nearly optimal signs at `β` follow the chains of its interpolants. -/
theorem follow (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ e > 0, ∃ K0 : ℕ, ∀ K ≥ K0, ∃ M0 : ℕ,
    ∀ M ≥ M0, 0 < M → ∀ n, n = K * M → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (W : Walk μ n (mesh n)) (S : Ω → ℝ), W.Sign S →
      value β - W.score β S ≤ e → ∀ k < K, |W.Gam S (k * M) - chain (slope β K) K k| ≤ ε := by
  obtain ⟨e1, he1, ha⟩ := agree h (ε := (ε / 8) ^ 2) (by positivity)
  obtain ⟨K1, hK1⟩ := le_chord h he1
  refine ⟨e1 / 2, by positivity, max 2 K1, fun K hK => ?_⟩
  have hK2 : 2 ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by omega
  obtain ⟨e2, he2, hc⟩ := chain_close_all (K := K) (slope_nonneg h K) (half_pos hε)
  obtain ⟨M1, hM1⟩ := near_level h hK0 (lt_min he1 he2)
  obtain ⟨M2, hM2⟩ := ha K hK2
  refine ⟨max M1 M2, fun M hM hM0 n hn Ω _ μ _ W S hS hv k hk => ?_⟩
  subst hn
  obtain ⟨S', hS', hs⟩ := hM1 M ((le_max_left _ _).trans hM) hM0 W
  have g1 : level β K - W.score (chord β K) S ≤ e1 := by
    have a1 := level_le_value h hK0
    have a2 := Walk.score_le_score (W := W) (β := β) (β' := chord β K) (δ := e1)
      (Nat.mul_pos hK0 hM0) hS fun k _ => hK1 K ((le_max_right _ _).trans hK) hK0 _ (node_mem _ _)
    linarith
  have g2 : level β K - W.score (chord β K) S' ≤ e1 := by
    have := min_le_left e1 e2; linarith
  have g3 := hM2 M ((le_max_right _ _).trans hM) hM0 W S S' hS hS' g1 g2
  have g4 := Walk.Gam_close hS hS' (k * M)
  have g5 := hc M hM0 W S' hS' (by
    have a1 := min_le_right e1 e2
    rw [score_chord hK0 hM0, level] at hs
    linarith) k hk
  have g6 : √(μ.real {ω | S ω ≠ S' ω}) ≤ ε / 8 :=
    Real.sqrt_le_iff.2 ⟨by positivity, g3⟩
  calc _ = |(W.Gam S (k * M) - W.Gam S' (k * M)) + (W.Gam S' (k * M) - chain (slope β K) K k)| := by
        congr 1; ring
    _ ≤ 4 * (ε / 8) + ε / 2 := (abs_add_le _ _).trans (add_le_add (g4.trans (by linarith)) g5)
    _ = ε := by ring

/-- Nearly optimal signs exist on some fine refinement of any grid. -/
lemma good (h : Cone β) {e : ℝ} (he : 0 < e) {K : ℕ} (hK : 0 < K) (M0 : ℕ) : ∃ M ≥ M0, 0 < M ∧
    ∃ S, (canon (K * M) (mesh (K * M))).Sign S ∧
      value β - (canon (K * M) (mesh (K * M))).score β S ≤ e := by
  obtain ⟨N, hN, M1, hM1⟩ := near_value h he
  have a := hM1 (K * (M0 + M1 + 1)) (by nlinarith) (Nat.mul_pos hK (by omega))
    (canon (N * (K * (M0 + M1 + 1))) (mesh (N * (K * (M0 + M1 + 1)))))
  have e1 : N * (K * (M0 + M1 + 1)) = K * (N * (M0 + M1 + 1)) := by ring
  rw [e1] at a
  obtain ⟨S, hS, h1⟩ := a
  exact ⟨N * (M0 + M1 + 1), by nlinarith, Nat.mul_pos hN (by omega), S, hS, by linarith⟩

/-- Chain of the interpolant with `2 ^ i` steps, as a function of time. -/
def flow (β : ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ := chain (slope β (2 ^ i)) (2 ^ i) ⌊t * 2 ^ i⌋₊

lemma floor_lt {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (i : ℕ) : ⌊t * 2 ^ i⌋₊ < 2 ^ i := by
  rw [Nat.floor_lt (by positivity)]
  push_cast
  nlinarith [show (0 : ℝ) < 2 ^ i by positivity]

/-- Almost monotonicity of the flows, with bounds. -/
lemma flow_cauchy (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ i0 : ℕ, ∀ i ≥ i0, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    t < 1 → ∀ j ≥ i, flow β i s ≤ flow β j t + ε ∧ -ε ≤ flow β i s ∧ flow β i s ≤ 1 + ε := by
  obtain ⟨e, he, K0, hK0⟩ := follow h (half_pos hε)
  refine ⟨K0, fun i hi s t hs hst ht j hj => ?_⟩
  have big : ∀ m : ℕ, m ≤ 2 ^ m := fun m => Nat.lt_two_pow_self.le
  obtain ⟨M1, hM1⟩ := hK0 (2 ^ i) (hi.trans (big i))
  obtain ⟨M2, hM2⟩ := hK0 (2 ^ j) ((hi.trans hj).trans (big j))
  obtain ⟨M, hM, hMp, S, hS, hv⟩ := good h he (K := 2 ^ j) (by positivity) (max M1 M2)
  have e1 : 2 ^ j * M = 2 ^ i * (2 ^ (j - i) * M) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  have q1 : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
  have a := hM1 (2 ^ (j - i) * M) (by nlinarith [le_max_left M1 M2]) (by positivity) _ e1 _ S hS hv _
    (floor_lt hs (hst.trans_lt ht) i)
  have b := hM2 M ((le_max_right _ _).trans hM) hMp _ rfl _ S hS hv _ (floor_lt (hs.trans hst) ht j)
  have c : ⌊s * 2 ^ i⌋₊ * (2 ^ (j - i) * M) ≤ ⌊t * 2 ^ j⌋₊ * M := by
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ (Nat.le_floor ?_)
    push_cast
    have h1 : (⌊s * 2 ^ i⌋₊ : ℝ) ≤ s * 2 ^ i := Nat.floor_le (by positivity)
    have h2 : (2 : ℝ) ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [h2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right hst (by positivity)
  have d := Walk.Gam_mono hS c
  have a' := abs_le.1 a
  have b' := abs_le.1 b
  have n1 := Walk.Gam_nonneg (W := canon (2 ^ j * M) (mesh (2 ^ j * M))) S
    (⌊s * 2 ^ i⌋₊ * (2 ^ (j - i) * M))
  have n2 := Walk.Gam_le (W := canon (2 ^ j * M) (mesh (2 ^ j * M))) S
    (⌊s * 2 ^ i⌋₊ * (2 ^ (j - i) * M))
  unfold flow
  exact ⟨by linarith, by linarith, by linarith⟩

lemma almost_mono {a : ℕ → ℝ} {C : ℝ} {i1 : ℕ} (hb : ∀ i ≥ i1, |a i| ≤ C)
    (h : ∀ ε > 0, ∃ i0, ∀ i ≥ i0, ∀ j ≥ i, a i ≤ a j + ε) : ∃ L, Tendsto a atTop (𝓝 L) := by
  have b1 : IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨C, eventually_map.2 (eventually_atTop.2 ⟨i1, fun i hi => (abs_le.1 (hb i hi)).2⟩)⟩
  have b2 : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨-C, eventually_map.2 (eventually_atTop.2 ⟨i1, fun i hi => (abs_le.1 (hb i hi)).1⟩)⟩
  refine ⟨liminf a atTop, tendsto_of_le_liminf_of_limsup_le le_rfl ?_ b1 b2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨i0, h0⟩ := h ε hε
  refine limsup_le_of_le b2.isCoboundedUnder_flip (eventually_atTop.2 ⟨i0, fun i hi => ?_⟩)
  have : a i - ε ≤ liminf a atTop := le_liminf_of_le b1.isCoboundedUnder_flip
    (eventually_atTop.2 ⟨i, fun j hj => by linarith [h0 i hi j hj]⟩)
  linarith

/-- Limiting mean square prediction of the optimal sign at price `β`. -/
def Gamma (β : ℝ → ℝ) (t : ℝ) : ℝ := limUnder atTop fun i => flow β i t

theorem flow_lim (h : Cone β) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Tendsto (fun i => flow β i t) atTop (𝓝 (Gamma β t)) := by
  obtain ⟨i1, hi1⟩ := flow_cauchy h one_pos
  refine tendsto_nhds_limUnder (almost_mono (C := 2) (i1 := i1) (fun i hi => ?_) fun ε hε => ?_)
  · have := (hi1 i hi t t h0 le_rfl h1 i le_rfl).2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨i0, h2⟩ := flow_cauchy h hε
    exact ⟨i0, fun i hi j hj => (h2 i hi t t h0 le_rfl h1 j hj).1⟩

lemma Gamma_mono (h : Cone β) : MonotoneOn (Gamma β) (Ico 0 1) := fun s hs t ht hst => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨i0, h2⟩ := flow_cauchy h hε
  exact le_of_tendsto_of_tendsto (flow_lim h hs.1 hs.2) ((flow_lim h ht.1 ht.2).add_const ε)
    (eventually_atTop.2 ⟨i0, fun i hi => (h2 i hi s t hs.1 hst ht.2 i le_rfl).1⟩)

lemma Gamma_mem (h : Cone β) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : Gamma β t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨i0, h2⟩ := flow_cauchy h hε
    exact ge_of_tendsto ((flow_lim h h0 h1).add_const ε)
      (eventually_atTop.2 ⟨i0, fun i hi => by linarith [(h2 i hi t t h0 le_rfl h1 i le_rfl).2.1]⟩)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨i0, h2⟩ := flow_cauchy h hε
    exact le_of_tendsto (flow_lim h h0 h1)
      (eventually_atTop.2 ⟨i0, fun i hi => (h2 i hi t t h0 le_rfl h1 i le_rfl).2.2⟩)

lemma Gamma_zero (h : Cone β) : Gamma β 0 = 0 := by
  have h1 : ∀ i ≥ 1, flow β i 0 = 0 := fun i hi => by
    obtain ⟨c, hc, _⟩ := curve h (K := 2 ^ i) (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hi)
    have := even_slope hc (run_even (fun x => abs_neg x) _ _)
    simp only [flow, chain, zero_mul, Nat.floor_zero, Nat.sub_zero]
    change (pull (slope β (2 ^ i)) (mesh (2 ^ i)) (fun x => |x|) sgn 0 (2 ^ i) 0) ^ 2 = 0
    rw [this]; norm_num
  exact tendsto_nhds_unique (flow_lim h le_rfl one_pos) (tendsto_const_nhds.congr'
    (eventually_atTop.2 ⟨1, fun i hi => (h1 i hi).symm⟩))

end GaussianRounds

#print axioms GaussianRounds.follow
#print axioms GaussianRounds.Gamma_zero
#print axioms GaussianRounds.Gamma_mem
