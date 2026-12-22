import RoundFront
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The slope of the value function in space. It is bounded by one, increasing, Lipschitz away from
time one, continuous in time, and it is the uniform limit of the slopes of the recursions. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {β : ℝ → ℝ}

/-- Slope of the recursion with `K` slopes of `-β`, each used for `M` steps, before step `j`. -/
def swell (β : ℝ → ℝ) (K M j : ℕ) : ℝ → ℝ :=
  pull (fun i => slope β K (i / M)) (mesh (K * M)) (fun x => |x|) sgn j (K * M - j)

/-- **Slope of the value function** in space. -/
def drift (β : ℝ → ℝ) (t x : ℝ) : ℝ := deriv (front β t) x

lemma slope_late (h : Cone β) {K k : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ)
    (hk : ((k + 1 : ℕ) : ℝ) / K ≤ 1 - δ) : slope β K k ≤ β 0 / δ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_iff₀ hK'] at hk
  have hk1 : k + 1 < K := by
    have : ((k + 1 : ℕ) : ℝ) < K := by nlinarith
    exact_mod_cast this
  have a := Finset.card_nsmul_le_sum (Finset.Ico (k + 1) K) (fun i => slope β K i * (1 / (K : ℝ)))
    (slope β K k * (1 / (K : ℝ))) fun i hi => by
      obtain ⟨a, b⟩ := Finset.mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_right (slope_mono h (by omega) b) (by positivity)
  rw [slope_tele hK hk1.le, nsmul_eq_mul, Nat.card_Ico, node_end hK, Nat.cast_sub hk1.le] at a
  have b0 := h.le_zero (node_mem K (k + 1))
  have b1 := h.last
  have s0 := slope_nonneg h K k
  rw [le_div_iff₀ hδ]
  have c : slope β K k * δ ≤ ((K : ℝ) - (k + 1 : ℕ)) * (slope β K k * (1 / K)) := by
    have : δ ≤ ((K : ℝ) - (k + 1 : ℕ)) / K := by rw [le_div_iff₀ hK']; linarith
    calc _ ≤ slope β K k * (((K : ℝ) - (k + 1 : ℕ)) / K) := mul_le_mul_of_nonneg_left this s0
      _ = _ := by ring
  linarith

/-- Close convex functions have close slopes when one of them has bounded curvature. -/
lemma slope_gap {f s c g s' c' : ℝ → ℝ} (hf : Fine f s c) (hg : Fine g s' c') {C ε : ℝ} (hC : 0 < C)
    (hc : ∀ x, c' x ≤ C) (hε : 0 < ε) (near : ∀ x, |f x - g x| ≤ ε) (x : ℝ) :
    |s x - s' x| ≤ 3 * √(C * ε) := by
  set r := √(ε / C) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have rr : C * r ^ 2 = ε := by rw [hr, Real.sq_sqrt (by positivity)]; field_simp
  have e : √(C * ε) = C * r := by
    rw [← rr, show C * (C * r ^ 2) = (C * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have key : ∀ t : ℝ, |t| = r → t * (s x - s' x) ≤ 3 * ε := fun t ht => by
    have a := hf.tangent x t
    have b := (abs_le.1 (hg.taylor hc x t)).2
    have c1 := (abs_le.1 (near x)).1
    have c2 := (abs_le.1 (near (x + t))).2
    have t2 : C * t ^ 2 = ε := by rw [← sq_abs, ht, rr]
    linarith
  have a := key r (abs_of_pos r0)
  have b := key (-r) (by rw [abs_neg, abs_of_pos r0])
  rw [e, abs_le]
  have c : 3 * ε = r * (3 * (C * r)) := by rw [← rr]; ring
  rw [c] at a b
  constructor
  · have : r * (-(s x - s' x)) ≤ r * (3 * (C * r)) := by linarith
    linarith [le_of_mul_le_mul_left this r0]
  · exact le_of_mul_le_mul_left a r0

/-- Bound for the curvature before time `1 - δ`. -/
def bound (β : ℝ → ℝ) (δ : ℝ) : ℝ := β 0 / (δ / 4) + 1 / √(δ / 4)

lemma bound_pos (h : Cone β) {δ : ℝ} (hδ : 0 < δ) : 0 < bound β δ := by
  have := h.nonneg (left_mem_Icc.2 zero_le_one)
  unfold bound; positivity

/-- Curvature of the recursions away from time one. -/
theorem ripple_fine (h : Cone β) {δ : ℝ} (hδ : 0 < δ) {K M : ℕ} (hM : 0 < M) (hK : 4 / δ ≤ K) {j : ℕ}
    (hj : (j : ℝ) / (K * M : ℕ) ≤ 1 - δ) :
    ∃ c, Fine (ripple β K M j) (swell β K M j) c ∧ ∀ x, c x ≤ bound β δ := by
  have hK' : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hK'
  have hN : 0 < K * M := Nat.mul_pos hK0 hM
  have hN' : (0 : ℝ) < (K * M : ℕ) := by exact_mod_cast hN
  have hKN : (K : ℝ) ≤ (K * M : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right K hM
  rw [div_le_iff₀ hδ] at hK
  rw [div_le_iff₀ hN'] at hj
  set n := ⌈δ * (K * M : ℕ) / 4⌉₊ with hn
  have n1 := Nat.le_ceil (δ * (K * M : ℕ) / 4)
  have n2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ δ * (K * M : ℕ) / 4)).le
  rw [← hn] at n1 n2
  have hKd : 4 ≤ δ * (K * M : ℕ) := by nlinarith
  have n0 : 0 < n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le (by linarith) n1
    exact_mod_cast this
  have jn : j + n < K * M := by
    have : ((j + n : ℕ) : ℝ) < (K * M : ℕ) := by push_cast at *; nlinarith
    exact_mod_cast this
  have hd := mesh_ne hN 0
  obtain ⟨c, hc, hcC⟩ := left_fine (l := fun i => slope β K (i / M)) (fun i => slope_nonneg h _ _) hd
    (L := β 0 / (δ / 4)) (k := j) (n := n) (fun i _ hi => by
      refine slope_late h hK0 (by positivity) ?_
      rw [div_le_iff₀ hK']
      have a : ((i / M : ℕ) : ℝ) ≤ i / M := Nat.cast_div_le
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have b : (i : ℝ) ≤ j + n := by exact_mod_cast hi.le
      have c : (i : ℝ) / M ≤ (1 - δ / 2) * K := by
        rw [div_le_iff₀ hM']
        push_cast at *
        nlinarith
      push_cast
      nlinarith) n0 (K * M - j - n - 1)
  rw [show n + (K * M - j - n - 1 + 1) = K * M - j by omega] at hc
  refine ⟨c, hc, fun x => (hcC x).trans (add_le_add le_rfl ?_)⟩
  refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
  rw [mesh_coe, mul_one_div, le_div_iff₀ hN']
  linarith

/-- The slopes of two fine recursions are close at close times. -/
theorem swell_cauchy (h : Cone β) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ K0 : ℕ, 0 < K0 ∧ ∃ ρ > 0,
    ∀ K ≥ K0, ∀ M > 0, ∀ i : ℕ, (i : ℝ) / (K * M : ℕ) ≤ 1 - δ → ∀ K' ≥ K0, ∀ M' > 0, ∀ i' : ℕ,
      (i' : ℝ) / (K' * M' : ℕ) ≤ 1 - δ → |(i' : ℝ) / (K' * M' : ℕ) - i / (K * M : ℕ)| ≤ ρ →
        ∀ x, |swell β K M i x - swell β K' M' i' x| ≤ ε := by
  have C0 := bound_pos h hδ
  set C := bound β δ
  obtain ⟨K0, hK0, ρ, ρ0, H⟩ := ripple_front h (show 0 < ε ^ 2 / (18 * C) by positivity)
  obtain ⟨K1, hK1⟩ := exists_nat_ge (4 / δ)
  refine ⟨max K0 K1, lt_of_lt_of_le hK0 (le_max_left _ _), ρ, ρ0,
    fun K hK M hM i hi K' hK' M' hM' i' hi' near x => ?_⟩
  have big : ∀ K ≥ max K0 K1, 4 / δ ≤ (K : ℝ) := fun K hK =>
    hK1.trans (by exact_mod_cast (le_max_right _ _).trans hK)
  have le : ∀ K ≥ max K0 K1, ∀ M > 0, ∀ i : ℕ, (i : ℝ) / (K * M : ℕ) ≤ 1 - δ → i ≤ K * M ∧
      (i : ℝ) / (K * M : ℕ) ∈ Icc (0 : ℝ) 1 := fun K hK M hM i hi => by
    have : 0 < K := lt_of_lt_of_le hK0 ((le_max_left _ _).trans hK)
    have hN' : (0 : ℝ) < (K * M : ℕ) := by exact_mod_cast Nat.mul_pos this hM
    refine ⟨?_, by positivity, by linarith⟩
    rw [div_le_iff₀ hN'] at hi
    have : (i : ℝ) ≤ (K * M : ℕ) := by nlinarith
    exact_mod_cast this
  obtain ⟨c, hc, hcC⟩ := ripple_fine h hδ hM (big K hK) hi
  obtain ⟨c', hc', hcC'⟩ := ripple_fine h hδ hM' (big K' hK') hi'
  obtain ⟨i1, i2⟩ := le K hK M hM i hi
  obtain ⟨i1', i2'⟩ := le K' hK' M' hM' i' hi'
  have a := slope_gap hc hc' C0 hcC' (show 0 < ε ^ 2 / (9 * C) by positivity) (fun x => by
    have a := abs_le.1 (H K ((le_max_left _ _).trans hK) M hM i i1 _ i2 (by simp [ρ0.le]) x)
    have b := abs_le.1 (H K' ((le_max_left _ _).trans hK') M' hM' i' i1' _ i2 near x)
    have e : ε ^ 2 / (9 * C) = ε ^ 2 / (18 * C) + ε ^ 2 / (18 * C) := by field_simp; norm_num
    rw [e, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]) x
  refine a.trans (le_of_eq ?_)
  rw [show C * (ε ^ 2 / (9 * C)) = (ε / 3) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
  ring

lemma floor_low {t : ℝ} (ht : 0 ≤ t) (T : ℕ) : (⌊t * T⌋₊ : ℝ) / (T * 1 : ℕ) ≤ t := by
  rw [mul_one]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa using ht
  · rw [div_le_iff₀ (by exact_mod_cast hT)]
    exact Nat.floor_le (by positivity)

lemma ripple_one (h : Cone β) (T j : ℕ) : ripple β T 1 j = wave β T j := by
  simpa using ripple_split h one_pos (K := T) j

/-- The value function is differentiable in space before time one, and its slope is the limit of the
slopes of the recursions. -/
theorem drift_lim (h : Cone β) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (front β t) (drift β t x) x ∧
      Tendsto (fun T : ℕ => swell β T 1 ⌊t * T⌋₊ x) atTop (𝓝 (drift β t x)) := by
  have δ0 : 0 < 1 - t := by linarith [ht.2]
  have low : ∀ T : ℕ, (⌊t * T⌋₊ : ℝ) / (T * 1 : ℕ) ≤ 1 - (1 - t) := fun T =>
    (floor_low ht.1 T).trans (by linarith)
  have cau : ∀ ε > 0, ∃ T0 : ℕ, ∀ T ≥ T0, ∀ S ≥ T0, ∀ x,
      |swell β T 1 ⌊t * T⌋₊ x - swell β S 1 ⌊t * S⌋₊ x| ≤ ε := fun ε hε => by
    obtain ⟨T0, hT0, ρ, ρ0, H⟩ := swell_cauchy h δ0 hε
    obtain ⟨T1, hT1, H1⟩ := small_step (half_pos ρ0)
    refine ⟨max T0 T1, fun T hT S hS x => ?_⟩
    have a1 := (le_max_left _ _).trans hT
    have b1 := (le_max_left _ _).trans hS
    refine H T a1 1 one_pos _ (low T) S b1 1 one_pos _ (low S) ?_ x
    have c := abs_le.1 ((floor_near (Ico_subset_Icc_self ht) (show 0 < T by omega)).2.trans
      (H1 T ((le_max_right _ _).trans hT)))
    have d := abs_le.1 ((floor_near (Ico_subset_Icc_self ht) (show 0 < S by omega)).2.trans
      (H1 S ((le_max_right _ _).trans hS)))
    rw [mul_one, mul_one, abs_le]; constructor <;> linarith [c.1, c.2, d.1, d.2]
  have lim : ∀ x, ∃ a, Tendsto (fun T : ℕ => swell β T 1 ⌊t * T⌋₊ x) atTop (𝓝 a) := fun x =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨T0, H⟩ := cau (ε / 2) (half_pos hε)
      exact ⟨T0, fun T hT S hS => (H T hT S hS x).trans_lt (half_lt_self hε)⟩)
  choose g hg using lim
  have uni : TendstoUniformly (fun (T : ℕ) x => swell β T 1 ⌊t * T⌋₊ x) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨T0, H⟩ := cau (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop T0] with T hT x
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [dist_comm, Real.dist_eq]
    refine le_of_tendsto (tendsto_const_nhds.sub (hg x)).abs ?_
    filter_upwards [eventually_ge_atTop T0] with S hS using H T hT S hS x
  obtain ⟨K1, hK1⟩ := exists_nat_ge (4 / (1 - t))
  have der : ∀ᶠ T : ℕ in atTop, ∀ x, HasDerivAt (wave β T ⌊t * T⌋₊) (swell β T 1 ⌊t * T⌋₊ x) x := by
    filter_upwards [eventually_ge_atTop K1] with T hT x
    obtain ⟨c, hc, -⟩ := ripple_fine h δ0 one_pos (hK1.trans (by exact_mod_cast hT)) (low T)
    rw [ripple_one h] at hc
    exact hc.ders x
  have fin := hasDerivAt_of_tendstoUniformly uni der
    (fun x => front_lim h (Ico_subset_Icc_self ht) x) x
  have e : drift β t x = g x := fin.deriv
  rw [e]
  exact ⟨fin, hg x⟩

/-- **Uniform convergence of the slopes.** -/
theorem swell_drift (h : Cone β) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ K0 : ℕ, 0 < K0 ∧ ∃ ρ > 0,
    ∀ K ≥ K0, ∀ M > 0, ∀ i : ℕ, (i : ℝ) / (K * M : ℕ) ≤ 1 - δ → ∀ t ∈ Icc (0 : ℝ) (1 - δ),
      |(i : ℝ) / (K * M : ℕ) - t| ≤ ρ → ∀ x, |swell β K M i x - drift β t x| ≤ ε := by
  obtain ⟨K0, hK0, ρ, ρ0, H⟩ := swell_cauchy h hδ hε
  obtain ⟨T1, hT1, H1⟩ := small_step (half_pos ρ0)
  refine ⟨K0, hK0, ρ / 2, by positivity, fun K hK M hM i hi t ht near x => ?_⟩
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  refine le_of_tendsto (tendsto_const_nhds.sub (drift_lim h ht' x).2).abs ?_
  filter_upwards [eventually_ge_atTop (max K0 T1)] with S hS
  have b1 := (le_max_left _ _).trans hS
  refine H K hK M hM i hi S b1 1 one_pos _ ((floor_low ht.1 S).trans ht.2) ?_ x
  have d := abs_le.1 ((floor_near (Ico_subset_Icc_self ht') (show 0 < S by omega)).2.trans
    (H1 S ((le_max_right _ _).trans hS)))
  have c := abs_le.1 near
  rw [mul_one, abs_le]; constructor <;> linarith [c.1, c.2, d.1, d.2]

lemma swell_abs (h : Cone β) {K M : ℕ} (hN : 0 < K * M) (i : ℕ) (x : ℝ) : |swell β K M i x| ≤ 1 :=
  (run_nice (fun _ => slope_nonneg h _ _) (mesh_ne hN) nice_abs _ i).bdd x

lemma swell_mono (h : Cone β) {K M : ℕ} (hN : 0 < K * M) (i : ℕ) : Monotone (swell β K M i) :=
  (run_nice (fun _ => slope_nonneg h _ _) (mesh_ne hN) nice_abs _ i).mono

lemma drift_abs (h : Cone β) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : ℝ) : |drift β t x| ≤ 1 := by
  refine le_of_tendsto (drift_lim h ht x).2.abs ?_
  filter_upwards [eventually_gt_atTop 0] with T hT using swell_abs h (by omega) _ x

lemma drift_mono (h : Cone β) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : Monotone (drift β t) :=
  fun x y hxy => by
    refine le_of_tendsto_of_tendsto (drift_lim h ht x).2 (drift_lim h ht y).2 ?_
    filter_upwards [eventually_gt_atTop 0] with T hT using swell_mono h (by omega) _ hxy

lemma drift_lip (h : Cone β) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 - δ)) (x y : ℝ) :
    |drift β t x - drift β t y| ≤ bound β δ * |x - y| := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨K1, hK1⟩ := exists_nat_ge (4 / δ)
  refine le_of_tendsto ((drift_lim h ht' x).2.sub (drift_lim h ht' y).2).abs ?_
  filter_upwards [eventually_ge_atTop K1] with T hT
  obtain ⟨c, hc, hcC⟩ := ripple_fine h hδ one_pos (hK1.trans (by exact_mod_cast hT))
    ((floor_low ht.1 T).trans ht.2)
  exact hc.lipc hcC x y

lemma drift_time (h : Cone β) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ ρ > 0, ∀ s ∈ Icc (0 : ℝ) (1 - δ),
    ∀ t ∈ Icc (0 : ℝ) (1 - δ), |s - t| ≤ ρ → ∀ x, |drift β s x - drift β t x| ≤ ε := by
  obtain ⟨K0, hK0, ρ, ρ0, H⟩ := swell_drift h hδ (half_pos hε)
  obtain ⟨T1, hT1, H1⟩ := small_step (half_pos ρ0)
  refine ⟨ρ / 2, by positivity, fun s hs t ht hst x => ?_⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  set S := max K0 T1
  have a := (floor_near hs' (lt_of_lt_of_le hK0 (le_max_left K0 T1))).2.trans
    (H1 S (le_max_right _ _))
  have a' := abs_le.1 a
  have b' := abs_le.1 hst
  have lo := (floor_low hs.1 S).trans hs.2
  have c := abs_le.1 (H S (le_max_left _ _) 1 one_pos _ lo s hs (by rw [mul_one]; linarith) x)
  have d := abs_le.1 (H S (le_max_left _ _) 1 one_pos _ lo t ht (by
    rw [mul_one, abs_le]; constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]) x)
  rw [abs_le]; constructor <;> linarith [c.1, c.2, d.1, d.2]

/-- The slope of the value function along a continuous path is continuous before time one. -/
theorem drift_cont (h : Cone β) {y : ℝ → ℝ} (hy : ContinuousOn y (Ico 0 1)) :
    ContinuousOn (fun s => drift β s (y s)) (Ico 0 1) := by
  intro s hs
  set δ := (1 - s) / 2 with hδ
  have δ0 : 0 < δ := by have := hs.2; simp only [hδ]; linarith
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have C0 := bound_pos h δ0
  obtain ⟨ρ, ρ0, H⟩ := drift_time h δ0 (show 0 < ε / 4 by positivity)
  obtain ⟨ρ', ρ0', H'⟩ := Metric.continuousWithinAt_iff.1 (hy s hs) (ε / (4 * bound β δ)) (by positivity)
  refine ⟨min (min ρ ρ') δ, by positivity, fun t ht hts => ?_⟩
  have t1 : dist t s < ρ := hts.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : dist t s < ρ' := hts.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : dist t s < δ := hts.trans_le (min_le_right _ _)
  rw [Real.dist_eq] at t1 t3
  have hs1 : s ∈ Icc (0 : ℝ) (1 - δ) := ⟨hs.1, by simp only [hδ]; linarith [hs.2]⟩
  have ht1 : t ∈ Icc (0 : ℝ) (1 - δ) := ⟨ht.1, by
    have := (abs_lt.1 t3).2; simp only [hδ] at this ⊢; linarith⟩
  have a := abs_le.1 (H t ht1 s hs1 t1.le (y t))
  have b := abs_le.1 (drift_lip h δ0 hs1 (y t) (y s))
  have c := (H' ht t2).le
  rw [Real.dist_eq, le_div_iff₀ (by positivity)] at c
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

end GaussianRounds

#print axioms GaussianRounds.ripple_fine
#print axioms GaussianRounds.drift_lim
#print axioms GaussianRounds.swell_drift
#print axioms GaussianRounds.drift_cont
