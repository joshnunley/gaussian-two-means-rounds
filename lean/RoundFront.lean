import RoundChange

/-! The value function of a concave price in continuous time, as the limit of the backward recursions
on finer and finer grids. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {β : ℝ → ℝ}

/-- The backward recursion with `K` slopes of `-β`, each used for `M` steps, before step `j`. -/
def ripple (β : ℝ → ℝ) (K M j : ℕ) : ℝ → ℝ :=
  run (fun i => slope β K (i / M)) (mesh (K * M)) (fun x => |x|) j (K * M - j)

/-- The backward recursion with `T` steps, before step `j`. -/
def wave (β : ℝ → ℝ) (T j : ℕ) : ℝ → ℝ := run (slope β T) (mesh T) (fun x => |x|) j (T - j)

/-- **The value function** at time `t`, the limit of the backward recursions. -/
def front (β : ℝ → ℝ) (t x : ℝ) : ℝ := limUnder atTop fun T : ℕ => wave β T ⌊t * T⌋₊ x

lemma slope_tele {N : ℕ} (hN : 0 < N) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, slope β N i * (1 / N) = β (node N a) - β (node N b) := by
  rw [Finset.sum_Ico_eq_sub _ hab, slope_sum hN, slope_sum hN]; ring

lemma node_refine {K M : ℕ} (hM : 0 < M) (k : ℕ) : node (K * M) (k * M) = node K k := by
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold node; push_cast; rw [mul_div_mul_right _ _ this]

/-- A slope on the coarse grid lies between the slopes at the ends of its cell. -/
lemma slope_cell (h : Cone β) {K M : ℕ} (hM : 0 < M) {k : ℕ} (hk : k + 1 < K) :
    slope β (K * M) (k * M) ≤ slope β K k ∧ slope β K k ≤ slope β (K * M) ((k + 1) * M) := by
  have hK : 0 < K := by omega
  have hN : 0 < K * M := Nat.mul_pos hK hM
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have top : (k + 1) * M < K * M := Nat.mul_lt_mul_of_pos_right hk hM
  have e : (M : ℝ) * slope β K k = ∑ i ∈ Finset.Ico (k * M) ((k + 1) * M), slope β (K * M) i := by
    have a := slope_tele (β := β) hN (Nat.mul_le_mul_right M (Nat.le_succ k))
    rw [node_refine hM, node_refine hM, ← Finset.sum_mul, mul_one_div,
      div_eq_iff (by positivity)] at a
    rw [a, slope]; push_cast; ring
  have card : ((Finset.Ico (k * M) ((k + 1) * M)).card : ℝ) = M := by
    rw [Nat.card_Ico, ← Nat.sub_mul]; simp
  constructor
  · have := Finset.card_nsmul_le_sum (Finset.Ico (k * M) ((k + 1) * M)) (slope β (K * M))
      (slope β (K * M) (k * M)) fun i hi => by
        obtain ⟨a, b⟩ := Finset.mem_Ico.1 hi
        exact slope_mono h a (by omega)
    rw [nsmul_eq_mul, card, ← e] at this
    exact le_of_mul_le_mul_left this hM'
  · have := Finset.sum_le_card_nsmul (Finset.Ico (k * M) ((k + 1) * M)) (slope β (K * M))
      (slope β (K * M) ((k + 1) * M)) fun i hi => slope_mono h (Finset.mem_Ico.1 hi).2.le top
    rw [nsmul_eq_mul, card, ← e] at this
    exact le_of_mul_le_mul_left this hM'

/-- Mean distance between the slopes on a grid and on its refinement. -/
def defect (β : ℝ → ℝ) (K M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (K * M), |slope β K (j / M) - slope β (K * M) j| * (1 / (K * M : ℕ))

lemma defect_le (h : Cone β) {K M r : ℕ} (hr : 0 < r) (hrK : r ≤ K) (hM : 0 < M) :
    defect β K M ≤ β 0 / r + 2 * (β (node K (K - r)) - β 1) := by
  have hK : 0 < K := by omega
  have hN : 0 < K * M := Nat.mul_pos hK hM
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hN' : (0 : ℝ) < (K * M : ℕ) := by exact_mod_cast hN
  have mid : (K - r) * M ≤ K * M := Nat.mul_le_mul_right M (Nat.sub_le _ _)
  have mid' : (K - r) * M < K * M := Nat.mul_lt_mul_of_pos_right (by omega) hM
  set D : ℕ → ℝ := fun k => slope β (K * M) (k * M)
  unfold defect
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) mid]
  refine add_le_add ?_ ?_
  · have a : ∑ j ∈ Finset.Ico 0 ((K - r) * M), |slope β K (j / M) - slope β (K * M) j| *
        (1 / ((K * M : ℕ) : ℝ)) ≤ ∑ j ∈ Finset.Ico (0 * M) ((0 + (K - r)) * M),
          (fun k => (D (k + 1) - D k) * (1 / ((K * M : ℕ) : ℝ))) (j / M) := by
      rw [zero_mul, zero_add]
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hj' := (Finset.mem_Ico.1 hj).2
      have hk : j / M < K - r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj')
      have lo : j / M * M ≤ j := Nat.div_mul_le_self j M
      have hi : j < (j / M + 1) * M := (Nat.div_lt_iff_lt_mul hM).1 (Nat.lt_succ_self _)
      have top : (j / M + 1) * M < K * M := Nat.mul_lt_mul_of_pos_right (by omega) hM
      obtain ⟨c1, c2⟩ := slope_cell h hM (K := K) (k := j / M) (by omega)
      have c3 := slope_mono h lo (by omega : j < K * M)
      have c4 := slope_mono h hi.le top
      rw [abs_le]; constructor <;> simp only [D] <;> linarith
    refine a.trans ?_
    rw [sum_refine (fun k => (D (k + 1) - D k) * (1 / ((K * M : ℕ) : ℝ))) hM, zero_add, ← Finset.sum_mul, ← Finset.range_eq_Ico, Finset.sum_range_sub]
    have b := Finset.card_nsmul_le_sum (Finset.Ico ((K - r) * M) (K * M))
      (fun i => slope β (K * M) i * (1 / ((K * M : ℕ) : ℝ))) (D (K - r) * (1 / ((K * M : ℕ) : ℝ)))
      fun i hi => by
        obtain ⟨a, b⟩ := Finset.mem_Ico.1 hi
        exact mul_le_mul_of_nonneg_right (slope_mono h a b) (by positivity)
    rw [slope_tele hN mid, nsmul_eq_mul, Nat.card_Ico, ← Nat.sub_mul,
      Nat.sub_sub_self hrK, node_end hN] at b
    push_cast at b ⊢
    have d0 : 0 ≤ D 0 := slope_nonneg h _ _
    have b0 := h.le_zero (node_mem (K * M) ((K - r) * M))
    have b1 := h.last
    rw [le_div_iff₀ hr']
    have c : 0 ≤ (M : ℝ) * (D 0 * (1 / (K * M))) * r := by positivity
    calc _ = r * M * (D (K - r) * (1 / (K * M))) - M * (D 0 * (1 / (K * M))) * r := by ring
      _ ≤ _ := by linarith
  · have a : ∑ j ∈ Finset.Ico ((K - r) * M) (K * M), |slope β K (j / M) - slope β (K * M) j| *
        (1 / ((K * M : ℕ) : ℝ)) ≤ ∑ j ∈ Finset.Ico ((K - r) * M) (K * M),
          ((fun k => slope β K k * (1 / ((K * M : ℕ) : ℝ))) (j / M) +
            slope β (K * M) j * (1 / ((K * M : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have c1 := slope_nonneg h K (j / M)
      have c2 := slope_nonneg h (K * M) j
      rw [abs_le]; constructor <;> linarith
    refine a.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, slope_tele hN mid, node_refine hM, node_end hN]
    have e := sum_refine (fun k => slope β K k * (1 / ((K * M : ℕ) : ℝ))) hM (K - r) r
    rw [Nat.sub_add_cancel hrK] at e
    rw [e, Finset.mul_sum]
    have e2 : ∀ k, (M : ℝ) * (slope β K k * (1 / ((K * M : ℕ) : ℝ))) = slope β K k * (1 / K) :=
      fun k => by push_cast; field_simp
    rw [Finset.sum_congr rfl fun k _ => e2 k, slope_tele hK (Nat.sub_le _ _), node_end hK]
    ring

lemma modulus (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    |s - t| ≤ δ → |β s - β t| ≤ ε := by
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous h.cont) ε hε
  refine ⟨δ / 2, by positivity, fun s hs t ht hst => ?_⟩
  have := hδ s hs t ht (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at this
  exact this.le

/-- Refining the grid changes the slopes little in mean, uniformly in the refinement. -/
theorem defect_small (h : Cone β) {ε : ℝ} (hε : 0 < ε) :
    ∃ K0 : ℕ, 0 < K0 ∧ ∀ K ≥ K0, ∀ M > 0, defect β K M ≤ ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * β 0 / ε)
  have b0 : 0 ≤ β 0 := h.nonneg (left_mem_Icc.2 zero_le_one)
  have hr' : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
  have hr0 : 0 < r := by exact_mod_cast hr'
  obtain ⟨δ, δ0, hδ⟩ := modulus h (show 0 < ε / 4 by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (r / δ)
  refine ⟨max k r, lt_of_lt_of_le hr0 (le_max_right _ _), fun K hK M hM => ?_⟩
  have hrK : r ≤ K := (le_max_right _ _).trans hK
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast (le_max_left _ _).trans hK
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  refine (defect_le h hr0 hrK hM).trans ?_
  have a : β 0 / r ≤ ε / 2 := by
    rw [div_le_iff₀ hr']
    rw [div_lt_iff₀ hε] at hr
    linarith
  have b := (abs_le.1 (hδ _ (node_mem K (K - r)) 1 (right_mem_Icc.2 zero_le_one) (by
    rw [node_of_le (Nat.sub_le _ _), Nat.cast_sub hrK, sub_div, div_self hK'.ne',
      sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hK']
    rw [div_lt_iff₀ δ0] at hk
    nlinarith))).2
  linarith

lemma ripple_wave (h : Cone β) {K M : ℕ} (hK : 0 < K) (hM : 0 < M) {j : ℕ} (hj : j ≤ K * M) (x : ℝ) :
    |ripple β K M j x - wave β (K * M) j x| ≤ 2 * defect β K M := by
  have hN : 0 < K * M := Nat.mul_pos hK hM
  have l1 : ∀ i, 0 ≤ slope β K (i / M) := fun i => slope_nonneg h _ _
  have l2 := slope_nonneg h (K * M)
  have sub : ∑ i ∈ Finset.Ico j (K * M), |slope β K (i / M) - slope β (K * M) i| *
      (1 / ((K * M : ℕ) : ℝ)) ≤ defect β K M :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun i _ _ => by positivity
  have a := run_change hN l2 l1 (Nat.add_sub_cancel' hj) x
  have b := run_change hN l1 l2 (Nat.add_sub_cancel' hj) x
  simp only [abs_sub_comm (slope β (K * M) _)] at b
  unfold ripple wave
  rw [abs_le]; constructor <;> linarith

lemma ripple_split (h : Cone β) {K M : ℕ} (hM : 0 < M) (j : ℕ) :
    ripple β K M (j * M) = wave β K j := by
  unfold ripple wave
  rw [← run_split (l := slope β K) (d := mesh K) (slope_nonneg h K) lip_abs.short hM (K - j) j,
    Nat.sub_mul]
  congr 1
  ext i; push_cast; rw [div_div]

lemma wave_refine (h : Cone β) {T : ℕ} (hT : 0 < T) {S : ℕ} (hS : 0 < S) {j : ℕ} (hj : j ≤ T)
    (x : ℝ) : |wave β T j x - wave β (T * S) (j * S) x| ≤ 2 * defect β T S := by
  rw [← ripple_split h hS j]
  exact ripple_wave h hT hS (Nat.mul_le_mul_right S hj) x

lemma wave_move (h : Cone β) {T : ℕ} (hT : 0 < T) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) (x : ℝ) :
    |wave β T i x - wave β T j x| ≤ 2 * (β (node T i) - β (node T j)) + √((j - i : ℕ) / T) := by
  have a := run_move hT (slope_nonneg h T) (j := i) (n := j - i) (m := T - j) (by omega) x
  rw [show i + (j - i) = j by omega, slope_tele hT hij,
    show j - i + (T - j) = T - i by omega] at a
  exact a

/-- The recursions on two fine grids are close at close times. -/
theorem wave_cauchy (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ T0 : ℕ, 0 < T0 ∧ ∃ δ > 0, ∀ T ≥ T0, ∀ S ≥ T0,
    ∀ i ≤ T, ∀ j ≤ S, |(i : ℝ) / T - j / S| ≤ δ → ∀ x, |wave β T i x - wave β S j x| ≤ ε := by
  obtain ⟨T0, hT0, hd⟩ := defect_small h (show 0 < ε / 8 by positivity)
  obtain ⟨δ, δ0, hδ⟩ := modulus h (show 0 < ε / 8 by positivity)
  refine ⟨T0, hT0, min δ ((ε / 4) ^ 2), by positivity, fun T hT S hS i hi j hj hij x => ?_⟩
  have T1 : 0 < T := by omega
  have S1 : 0 < S := by omega
  have T' : (0 : ℝ) < T := by exact_mod_cast T1
  have S' : (0 : ℝ) < S := by exact_mod_cast S1
  have a := wave_refine h T1 S1 hi x
  have b := wave_refine h S1 T1 hj x
  have a' := hd T hT S S1
  have b' := hd S hS T T1
  rw [mul_comm S T] at b
  have hN : 0 < T * S := Nat.mul_pos T1 S1
  have near : ∀ p q : ℕ, p ≤ q → q ≤ T * S → |(p : ℝ) / (T * S : ℕ) - q / (T * S : ℕ)| ≤
      min δ ((ε / 4) ^ 2) → |wave β (T * S) p x - wave β (T * S) q x| ≤ ε / 2 := fun p q hpq hq hh => by
    refine (wave_move h hN hpq hq x).trans ?_
    have c1 := (abs_le.1 (hδ _ (node_mem (T * S) p) _ (node_mem (T * S) q) (by
      rw [node_of_le (hpq.trans hq), node_of_le hq]; exact hh.trans (min_le_left _ _)))).2
    have c2 : √((q - p : ℕ) / (T * S : ℕ)) ≤ ε / 4 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [Nat.cast_sub hpq, sub_div]
      have := (abs_le.1 (hh.trans (min_le_right _ _))).1
      linarith
    linarith
  have e1 : ((i * S : ℕ) : ℝ) / (T * S : ℕ) = i / T := by push_cast; field_simp
  have e2 : ((j * T : ℕ) : ℝ) / (T * S : ℕ) = j / S := by push_cast; field_simp
  have c : |wave β (T * S) (i * S) x - wave β (T * S) (j * T) x| ≤ ε / 2 := by
    rcases le_total (i * S) (j * T) with q | q
    · exact near _ _ q (by rw [mul_comm T S]; exact Nat.mul_le_mul_right T hj) (by rw [e1, e2]; exact hij)
    · rw [abs_sub_comm]
      exact near _ _ q (Nat.mul_le_mul_right S hi) (by rw [e1, e2, abs_sub_comm]; exact hij)
  have a1 := abs_le.1 a
  have b1 := abs_le.1 b
  have c1 := abs_le.1 c
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, c1.1, c1.2]

lemma floor_near {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {T : ℕ} (hT : 0 < T) :
    ⌊t * T⌋₊ ≤ T ∧ |(⌊t * T⌋₊ : ℝ) / T - t| ≤ 1 / T := by
  have T' : (0 : ℝ) < T := by exact_mod_cast hT
  have h0 : 0 ≤ t * T := mul_nonneg ht.1 T'.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (t * T)
  constructor
  · have : (⌊t * T⌋₊ : ℝ) ≤ T := h1.trans (mul_le_of_le_one_left T'.le ht.2)
    exact_mod_cast this
  · rw [div_sub' T'.ne', abs_div, abs_of_pos T', div_le_div_iff_of_pos_right T', abs_le]
    constructor <;> linarith

lemma small_step {δ : ℝ} (hδ : 0 < δ) : ∃ T0 : ℕ, 0 < T0 ∧ ∀ T ≥ T0, (1 : ℝ) / (T : ℕ) ≤ δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have k0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  refine ⟨k, by exact_mod_cast k0, fun T hT => ?_⟩
  have : (k : ℝ) ≤ T := by exact_mod_cast hT
  rw [div_le_iff₀ (k0.trans_le this)]
  rw [div_lt_iff₀ hδ] at hk
  nlinarith

/-- The recursions converge. -/
theorem front_lim (h : Cone β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    Tendsto (fun T : ℕ => wave β T ⌊t * T⌋₊ x) atTop (𝓝 (front β t x)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_))
  obtain ⟨T0, hT0, δ, δ0, H⟩ := wave_cauchy h (half_pos hε)
  obtain ⟨T1, hT1, H1⟩ := small_step (half_pos δ0)
  refine ⟨max T0 T1, fun T hT S hS => ?_⟩
  have a1 := (le_max_left _ _).trans hT
  have a2 := (le_max_right _ _).trans hT
  have b1 := (le_max_left _ _).trans hS
  have b2 := (le_max_right _ _).trans hS
  obtain ⟨c1, c2⟩ := floor_near ht (show 0 < T by omega)
  obtain ⟨d1, d2⟩ := floor_near ht (show 0 < S by omega)
  rw [Real.dist_eq]
  refine (H T a1 S b1 _ c1 _ d1 ?_ x).trans_lt (half_lt_self hε)
  have c3 := abs_le.1 (c2.trans (H1 T a2))
  have d3 := abs_le.1 (d2.trans (H1 S b2))
  rw [abs_le]; constructor <;> linarith [c3.1, c3.2, d3.1, d3.2]

/-- **Uniform convergence** to the value function, in space and time. -/
theorem wave_front (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ T0 : ℕ, 0 < T0 ∧ ∃ δ > 0, ∀ T ≥ T0, ∀ i ≤ T,
    ∀ t ∈ Icc (0 : ℝ) 1, |(i : ℝ) / T - t| ≤ δ → ∀ x, |wave β T i x - front β t x| ≤ ε := by
  obtain ⟨T0, hT0, δ, δ0, H⟩ := wave_cauchy h hε
  obtain ⟨T1, hT1, H1⟩ := small_step (half_pos δ0)
  refine ⟨T0, hT0, δ / 2, by positivity, fun T hT i hi t ht hit x => ?_⟩
  refine le_of_tendsto ((tendsto_const_nhds.sub (front_lim h ht x)).abs) ?_
  filter_upwards [eventually_ge_atTop (max T0 T1)] with S hS
  have b1 := (le_max_left _ _).trans hS
  have b2 := (le_max_right _ _).trans hS
  obtain ⟨d1, d2⟩ := floor_near ht (show 0 < S by omega)
  refine H T hT S b1 i hi _ d1 ?_ x
  have c3 := abs_le.1 hit
  have d3 := abs_le.1 (d2.trans (H1 S b2))
  rw [abs_le]; constructor <;> linarith [c3.1, c3.2, d3.1, d3.2]

/-- The same for the recursions with repeated slopes. -/
theorem ripple_front (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ K0 : ℕ, 0 < K0 ∧ ∃ δ > 0, ∀ K ≥ K0, ∀ M > 0,
    ∀ i ≤ K * M, ∀ t ∈ Icc (0 : ℝ) 1, |(i : ℝ) / (K * M : ℕ) - t| ≤ δ → ∀ x,
      |ripple β K M i x - front β t x| ≤ ε := by
  obtain ⟨T0, hT0, δ, δ0, H⟩ := wave_front h (half_pos hε)
  obtain ⟨K1, hK1, H1⟩ := defect_small h (show 0 < ε / 4 by positivity)
  refine ⟨max T0 K1, lt_of_lt_of_le hT0 (le_max_left _ _), δ, δ0, fun K hK M hM i hi t ht hit x => ?_⟩
  have a1 := (le_max_left _ _).trans hK
  have a2 := (le_max_right _ _).trans hK
  have b := ripple_wave h (show 0 < K by omega) hM hi x
  have c := H (K * M) (a1.trans (Nat.le_mul_of_pos_right K hM)) i hi t ht hit x
  have d := H1 K a2 M hM
  have b' := abs_le.1 b
  have c' := abs_le.1 c
  rw [abs_le]; constructor <;> linarith [b'.1, b'.2, c'.1, c'.2]

/-- The value function at time one. -/
lemma front_end (h : Cone β) (x : ℝ) : front β 1 x = |x| := by
  refine tendsto_nhds_unique (front_lim h (right_mem_Icc.2 zero_le_one) x) ?_
  refine tendsto_const_nhds.congr fun T => ?_
  rw [one_mul, Nat.floor_natCast, wave, Nat.sub_self]; rfl

end GaussianRounds

#print axioms GaussianRounds.defect_small
#print axioms GaussianRounds.wave_front
#print axioms GaussianRounds.ripple_front
