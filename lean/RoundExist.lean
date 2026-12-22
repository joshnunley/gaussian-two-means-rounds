import RoundVary
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Existence and uniqueness of the optimal reciprocal price. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {β R : ℝ → ℝ} {u : ℝ}

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}

/-- The walk after step `j`. -/
def drop (W : Walk μ N d) (j : ℕ) : Walk μ (N - j) fun k => d (j + k) where
  G k := W.G (j + k)
  mono _ _ h := W.mono (Nat.add_le_add_left h j)
  le k := W.le _
  g k := W.g (j + k)
  gm k hk := W.gm (j + k) (by omega)
  gl k hk := W.gl (j + k) (by omega)
  gi k hk := W.gi (j + k) (by omega)

variable {W : Walk μ N d} {S : Ω → ℝ} [IsProbabilityMeasure μ]

lemma pos_gap (j : ℕ) (hj : j ≤ N) : Integrable (fun ω => W.pos N ω - W.pos j ω) μ ∧
    ∫ ω, |W.pos N ω - W.pos j ω| ∂μ ≤ √(∑ i ∈ Finset.range (N - j), (d (j + i) : ℝ)) := by
  obtain ⟨h1, _, h3⟩ := pos_sq (W.drop j) (k := N - j) le_rfl
  have e : ∀ ω, (W.drop j).pos (N - j) ω = W.pos N ω - W.pos j ω := fun ω => by
    have : N = j + (N - j) := by omega
    have a := Finset.sum_range_add (fun i => W.g i ω) j (N - j)
    rw [← this] at a
    simp only [pos, drop]
    linarith
  have h4 : Integrable (fun ω => W.pos N ω - W.pos j ω) μ :=
    (h1.integrable (by norm_num)).congr (Eventually.of_forall e)
  refine ⟨h4, ?_⟩
  rw [← h3]
  refine Real.le_sqrt_of_sq_le ?_
  have i1 : Integrable (fun ω => |(W.drop j).pos (N - j) ω|) μ := (h1.integrable (by norm_num)).abs
  set m := ∫ ω, |(W.drop j).pos (N - j) ω| ∂μ
  have b : 0 ≤ ∫ ω, (|(W.drop j).pos (N - j) ω| - m) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have e2 : ∀ ω, (|(W.drop j).pos (N - j) ω| - m) ^ 2 =
      (W.drop j).pos (N - j) ω ^ 2 - 2 * m * |(W.drop j).pos (N - j) ω| + m ^ 2 := fun ω => by
    rw [← sq_abs ((W.drop j).pos (N - j) ω)]; ring
  simp only [e2] at b
  have i2 := h1.integrable_sq
  have i3 : Integrable (fun ω => (W.drop j).pos (N - j) ω ^ 2 -
      2 * m * |(W.drop j).pos (N - j) ω|) μ := i2.sub (i1.const_mul _)
  rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
    integral_const_mul] at b
  simp only [integral_const, probReal_univ, one_smul] at b
  have e3 : ∫ ω, |W.pos N ω - W.pos j ω| ∂μ = m := by simp only [m, e]
  rw [e3]
  change 0 ≤ _ - 2 * m * m + m ^ 2 at b
  linarith

/-- Deciding a sign slightly early costs little. -/
theorem early {l : ℕ → ℝ} (hl : ∀ k, 0 ≤ l k) (h : W.Sign S) (j : ℕ) (hj : j ≤ N) : ∃ S',
    W.Sign S' ∧ Measurable[W.G j] S' ∧ W.worth l S ≤ W.worth l S' +
      2 * √(∑ i ∈ Finset.range (N - j), (d (j + i) : ℝ)) := by
  set l' : ℕ → ℝ := fun k => if k < j then l k else 0
  have hw := pred_control (W := W) S
  set Y := W.path l' 0 (W.pred S)
  have mY : Measurable[W.G j] (Y j) := path_meas hw hj
  set S' : Ω → ℝ := fun ω => sgn (Y j ω)
  have mS : Measurable[W.G j] S' := nice_abs.mono.measurable.comp mY
  have hS' : W.Sign S' := ⟨mS.mono (W.mono hj) le_rfl, fun ω => sgn_val _⟩
  refine ⟨S', hS', mS, ?_⟩
  have step : ∀ n, j + n ≤ N → ∀ ω, Y (j + n) ω = Y j ω + (W.pos (j + n) ω - W.pos j ω) := by
    intro n
    induction n with
    | zero => intro _ ω; simp
    | succ n ih =>
      intro hn ω
      have a : Y (j + (n + 1)) ω = Y (j + n) ω + l' (j + n) * d (j + n) * W.pred S (j + n) ω +
        W.g (j + n) ω := rfl
      have b : l' (j + n) = 0 := if_neg (by omega)
      have c : W.pos (j + (n + 1)) ω = W.pos (j + n) ω + W.g (j + n) ω := by
        rw [← add_assoc]; exact Finset.sum_range_succ _ _
      rw [a, b, ih (by omega), c]; ring
  have eN : ∀ ω, Y N ω = Y j ω + (W.pos N ω - W.pos j ω) := fun ω => by
    have := step (N - j) (by omega) ω
    rwa [show j + (N - j) = N by omega] at this
  obtain ⟨ig, hg⟩ := W.pos_gap j hj
  set δ := √(∑ i ∈ Finset.range (N - j), (d (j + i) : ℝ))
  have iN : Integrable (Y N) μ := path_int hw le_rfl
  have p1 := sign_path (l := l') h hw
  have p2 := sign_path (l := l') hS' hw
  have q : ∫ ω, S ω * Y N ω ∂μ ≤ ∫ ω, S' ω * Y N ω ∂μ + 2 * δ := by
    have : ∫ ω, S ω * Y N ω ∂μ ≤
        ∫ ω, (S' ω * Y N ω + 2 * |W.pos N ω - W.pos j ω|) ∂μ := by
      refine integral_mono (sign_int h iN) ((sign_int hS' iN).add (ig.abs.const_mul 2)) fun ω => ?_
      have a1 : S' ω * Y j ω = |Y j ω| := sgn_mul _
      have a2 := (le_abs_self _).trans (abs_mul (S ω) (Y N ω)).le
      rw [h.abs ω, one_mul, eN] at a2
      have a3 := abs_add_le (Y j ω) (W.pos N ω - W.pos j ω)
      have a4 := neg_abs_le (S' ω * (W.pos N ω - W.pos j ω))
      rw [abs_mul, hS'.abs ω, one_mul] at a4
      simp only
      rw [eN, mul_add (S' ω), a1]
      linarith
    rw [integral_add (sign_int hS' iN) (ig.abs.const_mul 2), integral_const_mul] at this
    linarith
  rw [p1, p2] at q
  unfold worth
  have r1 : ∀ i ∈ Finset.range N, l' i * d i * ∫ ω, W.pred S i ω * W.pred S' i ω ∂μ ≤
      l' i * d i / 2 * W.Gam S i + l' i * d i / 2 * W.Gam S' i := fun i _ => by
    have li : 0 ≤ l' i * d i := mul_nonneg (by simp only [l']; split_ifs <;> simp [hl]) (d i).2
    have : ∫ ω, W.pred S i ω * W.pred S' i ω ∂μ ≤ 1 / 2 * W.Gam S i + 1 / 2 * W.Gam S' i := by
      unfold Gam
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((pred_sq_i S i).const_mul _) ((pred_sq_i S' i).const_mul _)]
      refine integral_mono (pred_int S i (pred_i S' i))
        (((pred_sq_i S i).const_mul _).add ((pred_sq_i S' i).const_mul _)) fun ω => ?_
      nlinarith [sq_nonneg (W.pred S i ω - W.pred S' i ω)]
    have := mul_le_mul_of_nonneg_left this li
    linarith
  have r2 := Finset.sum_le_sum r1
  have r3 : ∀ i, ∫ ω, W.pred S i ω * W.pred S i ω ∂μ = W.Gam S i := fun i => by
    unfold Gam; congr 1; ext ω; ring
  simp only [r3] at q
  rw [Finset.sum_add_distrib] at r2
  have r4 : ∑ i ∈ Finset.range N, l i * d i / 2 * W.Gam S i -
      ∑ i ∈ Finset.range N, l' i * d i / 2 * W.Gam S i ≤
      ∑ i ∈ Finset.range N, l i * d i / 2 * W.Gam S' i -
      ∑ i ∈ Finset.range N, l' i * d i / 2 * W.Gam S' i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [l']
    split_ifs with hi
    · simp
    · have g1 : W.Gam S' i = 1 := Gam_end hS' (mS.mono (W.mono (by omega)) le_rfl)
      have g2 := Gam_le (W := W) S i
      have g3 : 0 ≤ l i * d i / 2 := by have := mul_nonneg (hl i) (d i).2; positivity
      rw [g1]
      have := mul_le_mul_of_nonneg_left g2 g3
      linarith
  have r5 : ∑ i ∈ Finset.range N, l' i * d i * W.Gam S i =
      2 * ∑ i ∈ Finset.range N, l' i * d i / 2 * W.Gam S i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end Walk

/-- Nearly optimal signs decided before the last step. -/
theorem near_early (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ N, 0 < N ∧ ∃ S,
    (canon (N + 1) (mesh (N + 1))).Sign S ∧ Measurable[(canon (N + 1) (mesh (N + 1))).G N] S ∧
      value β - ε ≤ (canon (N + 1) (mesh (N + 1))).score β S := by
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((4 / ε) ^ 2)
  obtain ⟨M, hM, hM1, g⟩ := good h (half_pos hε) (K := 1) one_pos (M0 + 2)
  rw [one_mul] at g
  obtain ⟨S, hS, hv⟩ := g
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  obtain ⟨S', hS', mS, h1⟩ := Walk.early (slope_nonneg h (N + 1)) hS N (by omega)
  refine ⟨N, by omega, S', hS', mS, ?_⟩
  rw [score_eq hM1] at hv ⊢
  have e : N + 1 - N = 1 := by omega
  rw [e, Finset.sum_range_one, mesh_coe] at h1
  have hN : (M0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast (by omega : M0 < N + 1)
  have hN' : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have : √(1 / (N + 1 : ℕ)) ≤ ε / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN']
    have : (ε / 4) ^ 2 * (4 / ε) ^ 2 = 1 := by field_simp
    nlinarith [sq_nonneg (ε / 4), hM0.trans hN, sq_pos_of_pos (by positivity : 0 < ε / 4)]
  linarith

/-- The score of an early sign does not see the end value. -/
lemma score_early {N : ℕ} (hN : 0 < N) {S} (hS : (canon (N + 1) (mesh (N + 1))).Sign S)
    (mS : Measurable[(canon (N + 1) (mesh (N + 1))).G N] S) (β : ℝ → ℝ) :
    (canon (N + 1) (mesh (N + 1))).score β S =
      ∫ ω, S ω * (canon (N + 1) (mesh (N + 1))).pos (N + 1) ω ∂(space (N + 1) (mesh (N + 1))) +
      (∑ k ∈ Finset.range N, (β (node (N + 1) k) - β (node (N + 1) (k + 1))) *
        (canon (N + 1) (mesh (N + 1))).Gam S k + β (node (N + 1) N)) / 2 := by
  have hN0 := hN
  unfold Walk.score Walk.load
  rw [Finset.sum_range_succ, Walk.Gam_end hS mS, node_end N.succ_pos]
  ring

/-- Lower sum of the reciprocal. -/
def low (R : ℝ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, 1 / N * (1 / R (node N i))

lemma grid_mem {N : ℕ} (hN : 0 < N) : ∀ k ≤ N, (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun k hk =>
  ⟨by positivity, (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hk)⟩

lemma grid_sum {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∫ s in (0 : ℝ)..1, f s =
      ∑ k ∈ Finset.range N, ∫ s in ((k : ℕ) : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, f s := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm := grid_mem hN
  have e := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / N) (n := N)
    fun k hk => hf.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact hm k hk.le)
      (by rw [uIcc_of_le zero_le_one]; exact hm (k + 1) hk))
  simp only [Nat.cast_zero, zero_div, div_self hN'] at e
  exact e.symm

lemma low_le (h : Rate R) {N : ℕ} (hN : 0 < N) : low R N ≤ ∫ t in (0 : ℝ)..1, 1 / R t := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := grid_mem hN
  rw [grid_sum hN h.inv, low]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by gcongr; exact k.le_succ
  have a := intervalIntegral.integral_mono_on_of_le_Ioo hle (f := fun _ => 1 / R (node N k))
    (g := fun t => 1 / R t) (μ := volume) (by simp)
    (h.inv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact hm k hk'.le)
      (by rw [uIcc_of_le zero_le_one]; exact hm (k + 1) hk'))) fun t ht => by
        have t1 : t < 1 := ht.2.trans_le (hm (k + 1) hk').2
        have t0 : 0 ≤ t := (hm k hk'.le).1.trans ht.1.le
        refine one_div_le_one_div_of_le (h.pos t ⟨t0, t1⟩) ?_
        rw [node_of_le hk'.le]
        exact h.anti (hm k hk'.le) ⟨t0, t1.le⟩ ht.1.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at a
  have e : ((k + 1 : ℕ) : ℝ) / N - k / N = 1 / N := by push_cast; ring
  rwa [e] at a

lemma step_int {N : ℕ} (hN : 0 < N) (F : ℕ → ℝ) (hF : ∀ k ≥ N, F k = F N) :
    IntervalIntegrable (fun s => F ⌊s * N⌋₊) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, F ⌊s * N⌋₊ = ∑ i ∈ Finset.range N, 1 / N * F i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have one : Wedge fun _ => 1 := ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => zero_le_one, by simp⟩
  have i := one.mul (floor_meas N F) (C := ∑ j ∈ Finset.range (N + 1), |F j|) fun s => by
    have hs : ∀ k ≤ N, |F k| ≤ ∑ j ∈ Finset.range (N + 1), |F j| := fun k hk =>
      Finset.single_le_sum (f := fun j => |F j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    rcases le_total ⌊s * N⌋₊ N with hc | hc
    · exact hs _ hc
    · rw [hF _ hc]; exact hs N le_rfl
  simp only [one_mul] at i
  refine ⟨i, ?_⟩
  rw [grid_sum hN i]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by gcongr; exact k.le_succ
  have : ∫ s in ((k : ℕ) : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, F ⌊s * N⌋₊ =
      ∫ _ in ((k : ℕ) : ℝ) / N..((k + 1 : ℕ) : ℝ) / N, F k := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (((k + 1 : ℕ) : ℝ) / N)] with s hs hs'
    rw [uIoc_of_le hle] at hs'
    have h1 := (div_lt_iff₀ hN').1 hs'.1
    have h2 := (lt_div_iff₀ hN').1 (hs'.2.lt_of_ne hs)
    push_cast at h2
    rw [(Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h1.le)).2 ⟨h1.le, h2⟩]
  rw [this, intervalIntegral.integral_const, smul_eq_mul]
  congr 1; push_cast; ring

/-- A price with bounded lower sums has a finite reciprocal integral. -/
lemma low_rate (h : Cone R) (hp : ∀ t ∈ Ico (0 : ℝ) 1, 0 < R t) {C : ℝ}
    (hC : ∀ N, 0 < N → low R N ≤ C) :
    IntervalIntegrable (fun t => 1 / R t) volume 0 1 ∧ ∫ t in (0 : ℝ)..1, 1 / R t ≤ C := by
  have s := fun n : ℕ => step_int n.succ_pos (fun i => 1 / R (node (n + 1) i)) fun k hk => by
    rw [node_big n.succ_pos hk, node_end n.succ_pos]
  refine fatou (f := fun n t => 1 / R (node (n + 1) ⌊t * (n + 1 : ℕ)⌋₊)) (fun n => (s n).1)
    (fun n t _ => one_div_nonneg.2 (h.nonneg (node_mem _ _)))
    (fun n => (s n).2.le.trans (hC _ n.succ_pos)) fun t ht => ?_
  have c : ContinuousAt R t := h.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have l1 : Tendsto (fun n : ℕ => node (n + 1) ⌊t * (n + 1 : ℕ)⌋₊) atTop (𝓝 t) := by
    have a := ((tendsto_nat_floor_mul_div_atTop ht.1.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1)
    refine a.congr fun n => ?_
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [node_of_le]
    · rfl
    · refine Nat.floor_le_of_le ?_
      nlinarith [ht.2]
  exact (tendsto_const_nhds).div (c.tendsto.comp l1) (hp t ⟨ht.1.le, ht.2⟩).ne'

lemma value_ge (h : Cone β) : β 0 / 2 ≤ value β := by
  have a := score_le_value' h one_pos (one_sign (canon 1 (mesh 1)))
  have g : (canon 1 (mesh 1)).Gam (fun _ => 1) 0 = 1 := Walk.Gam_end (one_sign _) measurable_const
  have p : ∫ ω, (1 : ℝ) * (canon 1 (mesh 1)).pos 1 ω ∂(space 1 (mesh 1)) = 0 := by
    have : ∀ ω, (1 : ℝ) * (canon 1 (mesh 1)).pos 1 ω = (canon 1 (mesh 1)).g 0 ω := fun ω => by
      simp [Walk.pos]
    simp only [this]
    exact Walk.g_mean one_pos
  unfold Walk.score Walk.load at a
  rw [p, Finset.sum_range_one, g, node_zero, zero_add 1, node_end one_pos] at a
  linarith

lemma concave_end {f : ℝ → ℝ} (h : ConcaveOn ℝ (Ico 0 1) f) (hc : ContinuousOn f (Icc 0 1)) :
    ConcaveOn ℝ (Icc 0 1) f := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have lim : ∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ => f (s * z)) (𝓝[Ico 0 1] 1) (𝓝 (f z)) := by
    intro z hz
    have l1 : Tendsto (fun s : ℝ => s * z) (𝓝[Ico 0 1] 1) (𝓝[Icc 0 1] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s * z) (𝓝 1) (𝓝 (1 * z)) := (continuous_id.mul_const z).tendsto 1
        rw [one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨mul_nonneg hs.1 hz.1, mul_le_one₀ hs.2.le hz.1 hz.2⟩
    exact (hc z hz).tendsto.comp l1
  have m : ∀ s ∈ Ico (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, s * z ∈ Ico (0 : ℝ) 1 := fun s hs z hz =>
    ⟨mul_nonneg hs.1 hz.1, lt_of_le_of_lt (mul_le_of_le_one_right hs.1 hz.2) hs.2⟩
  have ne : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one
  refine le_of_tendsto_of_tendsto (((lim x hx).const_smul a).add ((lim y hy).const_smul b))
    (lim (a • x + b • y) (convex_Icc 0 1 hx hy ha hb hab)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have := h.2 (m s hs x hx) (m s hs y hy) ha hb hab
  refine this.trans (le_of_eq ?_)
  congr 1; simp only [smul_eq_mul]; ring

/-- Least total cost. -/
def best (u : ℝ) : ℝ := sInf {v | ∃ R, Rate R ∧ v = total u R}

lemma one_rate : Rate fun _ => 1 where
  conc := concaveOn_const 1 (convex_Icc 0 1)
  anti _ _ _ _ _ := le_rfl
  cont := continuousOn_const
  last := zero_le_one
  pos _ _ := one_pos
  inv := by simp

lemma inv_ge (h : Rate R) : 1 / R 0 ≤ ∫ t in (0 : ℝ)..1, 1 / R t := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (f := fun _ => 1 / R 0)
    (μ := volume) (by simp) h.inv fun t ht =>
      one_div_le_one_div_of_le (h.pos t (Ioo_subset_Ico_self ht)) (h.le_zero (Ioo_subset_Icc_self ht))
  simpa using this

lemma total_ge (h : Rate R) (u : ℝ) : R 0 / 2 ≤ total u R ∧ u ^ 2 / 2 * (1 / R 0) ≤ total u R := by
  have a := value_ge h.toCone
  have b := mul_le_mul_of_nonneg_left (inv_ge h) (by positivity : 0 ≤ u ^ 2 / 2)
  have c := h.pos 0 ⟨le_rfl, one_pos⟩
  have d : 0 ≤ u ^ 2 / 2 * (1 / R 0) := by positivity
  unfold total
  constructor <;> linarith

lemma best_bdd (u : ℝ) : BddBelow {v | ∃ R, Rate R ∧ v = total u R} :=
  ⟨0, by
    rintro v ⟨R, h, rfl⟩
    have := (total_ge h u).1
    have := h.pos 0 ⟨le_rfl, one_pos⟩
    linarith⟩

/-- **An optimal reciprocal price exists.** -/
theorem exists_best {u : ℝ} (hu : 0 < u) : ∃ R, Best u R ∧ total u R = best u := by
  have ne : {v | ∃ R, Rate R ∧ v = total u R}.Nonempty := ⟨_, _, one_rate, rfl⟩
  have pick : ∀ n : ℕ, ∃ R, Rate R ∧ total u R ≤ best u + 1 / (n + 1) := fun n => by
    obtain ⟨v, ⟨R, hR, rfl⟩, h⟩ := exists_lt_of_csInf_lt ne
      (lt_add_of_pos_right (best u) (by positivity : (0 : ℝ) < 1 / (n + 1)))
    exact ⟨R, hR, h.le⟩
  choose Q hQ hv using pick
  have b1 : ∀ n, total u (Q n) ≤ best u + 1 := fun n => (hv n).trans (by
    have : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    linarith)
  set ρ := 2 * (best u + 1)
  have hi : ∀ n : ℕ, Q n 0 ≤ ρ := fun n => by have := (total_ge (hQ n) u).1; have := b1 n; simp only [ρ]; linarith
  have ρ0 : 0 < ρ := ((hQ 0).pos 0 ⟨le_rfl, one_pos⟩).trans_le (hi 0)
  set r0 := u ^ 2 / ρ
  have r00 : 0 < r0 := by positivity
  have lo : ∀ n : ℕ, r0 ≤ Q n 0 := fun n => by
    have a := (total_ge (hQ n) u).2.trans (b1 n)
    have p := (hQ n).pos 0 ⟨le_rfl, one_pos⟩
    rw [mul_one_div, div_le_iff₀ p] at a
    simp only [r0]; rw [div_le_iff₀ ρ0]; simp only [ρ]; linarith
  set 𝓤 : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
  have ul : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x, Tendsto (fun n => Q n t) 𝓤 (𝓝 x) := fun t ht => by
    obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ρ)).ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun n => Q n t) (by
        rw [le_principal_iff]
        change Icc 0 ρ ∈ Filter.map (fun n => Q n t) (hyperfilter ℕ : Filter ℕ)
        refine mem_map.2 (Eventually.of_forall fun n => ?_)
        exact ⟨(hQ n).nonneg ht, ((hQ n).le_zero ht).trans (hi n)⟩)
    exact ⟨x, hx⟩
  choose! r hr using ul
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have rc : ConcaveOn ℝ (Icc 0 1) r := ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab =>
    le_of_tendsto_of_tendsto (((hr x hx).const_smul a).add ((hr y hy).const_smul b))
      (hr _ (convex_Icc 0 1 hx hy ha hb hab))
      (Eventually.of_forall fun n => (hQ n).conc.2 hx hy ha hb hab)⟩
  have ra : AntitoneOn r (Icc 0 1) := fun x hx y hy hxy =>
    le_of_tendsto_of_tendsto (hr y hy) (hr x hx) (Eventually.of_forall fun n => (hQ n).anti hx hy hxy)
  have rn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ r t := fun t ht =>
    ge_of_tendsto (hr t ht) (Eventually.of_forall fun n => (hQ n).nonneg ht)
  have rz : r0 ≤ r 0 := ge_of_tendsto (hr 0 m0) (Eventually.of_forall lo)
  have rl : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * r 0 ≤ r t := fun t ht => by
    have a := rc.2 m0 m1 (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at a
    have := mul_nonneg ht.1 (rn 1 m1)
    linarith
  set L := sInf (r '' Ico 0 1)
  have Lb : BddBelow (r '' Ico 0 1) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩; exact rn t (Ico_subset_Icc_self ht)⟩
  have Ln : (r '' Ico (0 : ℝ) 1).Nonempty := ⟨_, 0, ⟨le_rfl, one_pos⟩, rfl⟩
  have L0 : 0 ≤ L := le_csInf Ln (by rintro _ ⟨t, ht, rfl⟩; exact rn t (Ico_subset_Icc_self ht))
  set P : ℝ → ℝ := fun t => if t < 1 then r t else L
  have Pe : ∀ t, t < 1 → P t = r t := fun t ht => if_pos ht
  have P1 : P 1 = L := if_neg (lt_irrefl _)
  have Pa : AntitoneOn P (Icc 0 1) := fun x hx y hy hxy => by
    rcases hy.2.eq_or_lt with h | h
    · rw [h, P1]
      rcases hx.2.eq_or_lt with h' | h'
      · rw [h', P1]
      · rw [Pe x h']; exact csInf_le Lb ⟨x, ⟨hx.1, h'⟩, rfl⟩
    · rw [Pe y h, Pe x (hxy.trans_lt h)]; exact ra hx hy hxy
  have Pc : ContinuousOn P (Icc 0 1) := by
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · rw [h, Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨_, ⟨s, hs, rfl⟩, hsL⟩ := exists_lt_of_csInf_lt Ln (lt_add_of_pos_right L hε)
      refine ⟨1 - s, by linarith [hs.2], fun {x} hx hd => ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])] at hd
      have a := Pa hx m1 hx.2
      have b := Pa (Ico_subset_Icc_self hs) hx (by linarith)
      rw [Pe s hs.2] at b
      rw [P1] at a ⊢
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    · rcases ht.1.eq_or_lt with h' | h'
      · rw [← h']
        have l1 : Tendsto (fun t : ℝ => (1 - t) * r 0) (𝓝[Icc 0 1] 0) (𝓝 (P 0)) := by
          have : Tendsto (fun t : ℝ => (1 - t) * r 0) (𝓝 0) (𝓝 ((1 - 0) * r 0)) :=
            ((continuous_const.sub continuous_id).mul_const _).tendsto 0
          rw [sub_zero, one_mul] at this
          rw [Pe 0 one_pos]; exact this.mono_left nhdsWithin_le_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 (tendsto_const_nhds (x := P 0)) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
            with x hx hx1
          rw [Pe x hx1]; exact rl x hx
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact Pa m0 hx hx.1
      · have c1 := (rc.subset Ioo_subset_Icc_self (convex_Ioo 0 1)).continuousOn isOpen_Ioo
        have c2 : ContinuousAt r t := c1.continuousAt (Ioo_mem_nhds h' h)
        refine (c2.congr ?_).continuousWithinAt
        filter_upwards [Iio_mem_nhds h] with x hx
        exact (Pe x hx).symm
  have Pcc : ConcaveOn ℝ (Icc 0 1) P := concave_end
    ((rc.subset Ico_subset_Icc_self (convex_Ico 0 1)).congr fun t ht => (Pe t ht.2).symm) Pc
  have cone : Cone P := ⟨Pcc, Pa, Pc, by rw [P1]; exact L0⟩
  have pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < P t := fun t ht => by
    rw [Pe t ht.2]
    exact lt_of_lt_of_le (mul_pos (by linarith [ht.2]) (r00.trans_le rz)) (rl t (Ico_subset_Icc_self ht))
  -- values at grid times before one converge
  have nl : ∀ N k : ℕ, k < N → node N k < 1 := fun N k hk => by
    rw [node_of_le hk.le, div_lt_one (by exact_mod_cast (by omega : 0 < N))]; exact_mod_cast hk
  have lim : ∀ N k : ℕ, k < N → Tendsto (fun n => Q n (node N k)) 𝓤 (𝓝 (P (node N k))) :=
    fun N k hk => by rw [Pe _ (nl N k hk)]; exact hr _ (node_mem _ _)
  have tl : Tendsto (fun n : ℕ => best u + 1 / ((n : ℝ) + 1)) 𝓤 (𝓝 (best u)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (best u)
    rw [add_zero] at this
    exact this.mono_left Nat.hyperfilter_le_atTop
  have key : ∀ N, 0 < N → ∀ N', 0 < N' → ∀ S, (canon (N' + 1) (mesh (N' + 1))).Sign S →
      Measurable[(canon (N' + 1) (mesh (N' + 1))).G N'] S →
      u ^ 2 / 2 * low P N + (canon (N' + 1) (mesh (N' + 1))).score P S ≤ best u := by
    intro N hN N' hN' S hS mS
    rw [score_early hN' hS mS]
    have l1 : Tendsto (fun n => low (Q n) N) 𝓤 (𝓝 (low P N)) := by
      refine tendsto_finsetSum _ fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      exact (tendsto_const_nhds.div (lim N i hi') (pos _ ⟨(node_mem _ _).1, nl N i hi'⟩).ne').const_mul _
    have l2 := (tendsto_finsetSum (Finset.range N') fun k hk =>
      ((lim (N' + 1) k (by have := Finset.mem_range.1 hk; omega)).sub
        (lim (N' + 1) (k + 1) (by have := Finset.mem_range.1 hk; omega))).mul_const
          ((canon (N' + 1) (mesh (N' + 1))).Gam S k)).add (lim (N' + 1) N' (by omega))
    refine le_of_tendsto_of_tendsto ((l1.const_mul (u ^ 2 / 2)).add ((l2.div_const 2).const_add
      (∫ ω, S ω * (canon (N' + 1) (mesh (N' + 1))).pos (N' + 1) ω ∂(space (N' + 1) (mesh (N' + 1))))))
      tl (Eventually.of_forall fun n => ?_)
    refine le_trans ?_ (hv n)
    have a := score_le_value' (hQ n).toCone N'.succ_pos hS
    rw [score_early hN' hS mS] at a
    have b := mul_le_mul_of_nonneg_left (low_le (hQ n) hN) (by positivity : 0 ≤ u ^ 2 / 2)
    unfold total
    exact add_le_add b a
  have fin : ∀ ε > 0, IntervalIntegrable (fun t => 1 / P t) volume 0 1 ∧
      total u P ≤ best u + ε := fun ε hε => by
    obtain ⟨N', hN', S, hS, mS, hs⟩ := near_early cone hε
    have a := low_rate cone pos (C := (best u - (canon (N' + 1) (mesh (N' + 1))).score P S) / (u ^ 2 / 2))
      fun N hN => by
        rw [le_div_iff₀ (by positivity)]
        linarith [key N hN N' hN' S hS mS]
    refine ⟨a.1, ?_⟩
    have b := a.2
    rw [le_div_iff₀ (by positivity)] at b
    unfold total; linarith
  have rate : Rate P := ⟨cone, pos, (fin 1 one_pos).1⟩
  have le : total u P ≤ best u := le_of_forall_pos_le_add fun ε hε => (fin ε hε).2
  have eq : total u P = best u := le_antisymm le (csInf_le (best_bdd u) ⟨P, rate, rfl⟩)
  exact ⟨P, ⟨rate, fun R' hR' => by rw [eq]; exact csInf_le (best_bdd u) ⟨R', hR', rfl⟩⟩, eq⟩

lemma value_mid {R R' : ℝ → ℝ} (h : Cone R) (h' : Cone R') :
    value (fun t => 1 / 2 * R t + 1 / 2 * R' t) ≤ (value R + value R') / 2 := by
  refine csSup_le ⟨_, 1, one_pos, _, one_sign _, rfl⟩ ?_
  rintro v ⟨N, hN, S, hS, rfl⟩
  have a := score_le_value' h hN hS
  have b := score_le_value' h' hN hS
  have c := (canon N (mesh N)).load_add R R' (1 / 2) (1 / 2) S
  unfold Walk.score at a b ⊢
  rw [c]; linarith

/-- **The optimal reciprocal price is unique.** -/
theorem best_unique {u : ℝ} (hu : 0 < u) {R R' : ℝ → ℝ} (h : Best u R) (h' : Best u R') :
    ∀ t ∈ Icc (0 : ℝ) 1, R t = R' t := by
  have hR := h.1
  have hR' := h'.1
  set M : ℝ → ℝ := fun t => 1 / 2 * R t + 1 / 2 * R' t
  have cone : Cone M := (hR.toCone.smul (by norm_num)).add (hR'.toCone.smul (by norm_num))
  have pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < M t := fun t ht => by
    have := hR.pos t ht; have := hR'.pos t ht; simp only [M]; positivity
  have point : ∀ t ∈ Ico (0 : ℝ) 1, 1 / M t ≤ 1 / 2 * (1 / R t) + 1 / 2 * (1 / R' t) ∧
      (1 / M t = 1 / 2 * (1 / R t) + 1 / 2 * (1 / R' t) → R t = R' t) := fun t ht => by
    have p := hR.pos t ht
    have p' := hR'.pos t ht
    have e : 1 / 2 * (1 / R t) + 1 / 2 * (1 / R' t) - 1 / M t =
        (R t - R' t) ^ 2 / (2 * R t * R' t * (R t + R' t)) := by
      simp only [M]; field_simp; ring
    have q : 0 < 2 * R t * R' t * (R t + R' t) := by positivity
    refine ⟨?_, fun hc => ?_⟩
    · have : 0 ≤ (R t - R' t) ^ 2 / (2 * R t * R' t * (R t + R' t)) := by positivity
      linarith
    · rw [hc, sub_self, eq_comm, div_eq_zero_iff] at e
      have := pow_eq_zero_iff (two_ne_zero) |>.1 (e.resolve_right q.ne')
      linarith
  have ia : IntervalIntegrable (fun t => 1 / 2 * (1 / R t) + 1 / 2 * (1 / R' t)) volume 0 1 :=
    (hR.inv.const_mul _).add (hR'.inv.const_mul _)
  have cM : ContinuousOn (fun t => 1 / M t) (Ico 0 1) :=
    continuousOn_const.div (cone.cont.mono Ico_subset_Icc_self) fun t ht => (pos t ht).ne'
  have im : IntervalIntegrable (fun t => 1 / M t) volume 0 1 := by
    refine ia.mono_fun ?_ ?_
    · rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
      exact (cM.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ioo_ae] with t ht ht'
      have m := Ioo_subset_Ico_self (ht ht')
      have a := (point t m).1
      have b := pos t m
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact a.trans (le_abs_self _)
  have rate : Rate M := ⟨cone, pos, im⟩
  have a1 := h.2 _ rate
  have a2 := h'.2 _ rate
  have a3 := value_mid hR.toCone hR'.toCone
  have z : ∫ t in (0 : ℝ)..1, (1 / 2 * (1 / R t) + 1 / 2 * (1 / R' t) - 1 / M t) = 0 := by
    have up : u ^ 2 / 2 * ∫ t in (0 : ℝ)..1, (1 / 2 * (1 / R t) + 1 / 2 * (1 / R' t) - 1 / M t) ≤ 0 := by
      rw [intervalIntegral.integral_sub ia im, intervalIntegral.integral_add
        (hR.inv.const_mul _) (hR'.inv.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      unfold total at a1 a2
      change value M ≤ _ at a3
      linarith
    have lo : 0 ≤ ∫ t in (0 : ℝ)..1, (1 / 2 * (1 / R t) + 1 / 2 * (1 / R' t) - 1 / M t) := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (f := fun _ => (0 : ℝ))
        (μ := volume) (by simp) (ia.sub im) fun t ht => sub_nonneg.2 (point t (Ioo_subset_Ico_self ht)).1
      rwa [intervalIntegral.integral_zero] at this
    exact le_antisymm (nonpos_of_mul_nonpos_right up (by positivity)) lo
  -- continuity upgrades the almost everywhere identity
  have ae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → R t = R' t := by
    have i := ia.sub im
    rw [intervalIntegral.integral_of_le zero_le_one] at z
    have nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun t => 1 / 2 * (1 / R t) + 1 / 2 * (1 / R' t) - 1 / M t := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ioo_ae] with t ht ht'
      exact sub_nonneg.2 (point t (Ioo_subset_Ico_self (ht (by rwa [uIoc_of_le zero_le_one])))).1
    have := (integral_eq_zero_iff_of_nonneg_ae nn i.1).1 z
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at this
    filter_upwards [this] with t ht ht'
    have e := ht (Ioo_subset_Ioc_self ht')
    refine (point t (Ioo_subset_Ico_self ht')).2 ?_
    simp only [Pi.zero_apply] at e
    linarith
  have cl : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1 ∩ {t | R t = R' t}) := by
    have d : Dense {t : ℝ | t ∈ Ioo (0 : ℝ) 1 → R t = R' t} := Measure.dense_of_ae ae
    have := d.open_subset_closure_inter (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
    rw [← closure_Ioo (zero_ne_one (α := ℝ))]
    refine closure_minimal (this.trans (closure_mono ?_)) isClosed_closure
    exact fun t ht => ⟨ht.1, ht.2 ht.1⟩
  have eq : EqOn R R' (Ioo 0 1 ∩ {t | R t = R' t}) := fun t ht => ht.2
  exact eq.of_subset_closure hR.cont hR'.cont
    (inter_subset_left.trans Ioo_subset_Icc_self) cl

end GaussianRounds

#print axioms GaussianRounds.exists_best
#print axioms GaussianRounds.best_unique
