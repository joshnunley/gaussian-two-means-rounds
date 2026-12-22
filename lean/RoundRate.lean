import RoundChain

/-! Reciprocal prices on the unit interval and the value of the sign problem at such a price. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

/-- Continuous nonnegative concave nonincreasing functions on the unit interval. -/
structure Cone (β : ℝ → ℝ) : Prop where
  conc : ConcaveOn ℝ (Icc 0 1) β
  anti : AntitoneOn β (Icc 0 1)
  cont : ContinuousOn β (Icc 0 1)
  last : 0 ≤ β 1

/-- Time `k / N`, stopped at one. -/
def node (N k : ℕ) : ℝ := min (k / N) 1

lemma node_mem (N k : ℕ) : node N k ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩

lemma node_zero (N : ℕ) : node N 0 = 0 := by simp [node]

lemma node_of_le {N k : ℕ} (hk : k ≤ N) : node N k = k / N := by
  rcases N.eq_zero_or_pos with h | h
  · subst h; simp [node]
  · exact min_eq_left ((div_le_one (by exact_mod_cast h)).2 (by exact_mod_cast hk))

lemma node_end {N : ℕ} (hN : 0 < N) : node N N = 1 := by
  rw [node_of_le le_rfl, div_self (by exact_mod_cast hN.ne')]

lemma node_big {N k : ℕ} (hN : 0 < N) (hk : N ≤ k) : node N k = 1 :=
  min_eq_right ((one_le_div (by exact_mod_cast hN)).2 (by exact_mod_cast hk))

lemma node_mono (N : ℕ) : Monotone (node N) := fun j k h => by
  refine min_le_min_right _ (div_le_div_of_nonneg_right ?_ (by positivity)); exact_mod_cast h

variable {β β' : ℝ → ℝ}

lemma Cone.nonneg (h : Cone β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ β t :=
  h.last.trans (h.anti ht (right_mem_Icc.2 zero_le_one) ht.2)

lemma Cone.le_zero (h : Cone β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : β t ≤ β 0 :=
  h.anti (left_mem_Icc.2 zero_le_one) ht ht.1

/-- Slope of `-β` between consecutive grid times. -/
def slope (β : ℝ → ℝ) (N k : ℕ) : ℝ := N * (β (node N k) - β (node N (k + 1)))

lemma slope_nonneg (h : Cone β) (N k : ℕ) : 0 ≤ slope β N k :=
  mul_nonneg (by positivity)
    (sub_nonneg.2 (h.anti (node_mem _ _) (node_mem _ _) (node_mono N k.le_succ)))

lemma slope_div {N : ℕ} (hN : 0 < N) (k : ℕ) :
    slope β N k * (1 / N) = β (node N k) - β (node N (k + 1)) := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [slope]; field_simp

lemma slope_sum {N : ℕ} (hN : 0 < N) (n : ℕ) :
    ∑ i ∈ Finset.range n, slope β N i * (1 / N) = β 0 - β (node N n) := by
  simp_rw [slope_div hN]
  rw [Finset.sum_range_sub', node_zero]

/-- Slopes before time one half are at most twice the initial value. -/
lemma slope_half (h : Cone β) {N k : ℕ} (hk : 2 * (k + 1) ≤ N) : slope β N k ≤ 2 * β 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk' : (2 : ℝ) * (k + 1) ≤ N := by exact_mod_cast hk
  have e1 : node N k = k / N := node_of_le (by omega)
  have e2 : node N (k + 1) = (k + 1) / N := by rw [node_of_le (by omega)]; push_cast; ring
  have m1 := node_mem N k
  have m2 := node_mem N (k + 1)
  have a := h.conc.slope_anti_adjacent m1 (right_mem_Icc.2 zero_le_one) (y := node N (k + 1))
    (by rw [e1, e2]; gcongr; linarith)
    (by rw [e2, div_lt_one hN]; linarith)
  have d1 : node N (k + 1) - node N k = 1 / N := by rw [e1, e2]; ring
  have d2 : (1 : ℝ) / 2 ≤ 1 - node N (k + 1) := by
    rw [e2, le_sub_comm, div_le_iff₀ hN]; linarith
  rw [d1, div_div_eq_mul_div, div_one] at a
  have e3 : slope β N k = -((β (node N (k + 1)) - β (node N k)) * N) := by rw [slope]; ring
  have e4 := h.le_zero m2
  have e5 := h.last
  have b : -((β 1 - β (node N (k + 1))) / (1 - node N (k + 1))) ≤ 2 * β 0 := by
    rw [← neg_div, div_le_iff₀ (by linarith)]
    have : 2 * β 0 * (1 / 2) ≤ 2 * β 0 * (1 - node N (k + 1)) :=
      mul_le_mul_of_nonneg_left d2 (by linarith [h.nonneg (left_mem_Icc.2 zero_le_one)])
    linarith
  rw [e3]; linarith

/-- Summation by parts against an increasing sequence in the unit interval. -/
lemma abel {a G : ℕ → ℝ} (hG : Monotone G) (h0 : 0 ≤ G 0) {n : ℕ} (h1 : G n ≤ 1)
    (ha : ∀ k ≤ n, a k ≤ 0) : ∑ k ∈ Finset.range n, (a k - a (k + 1)) * G k + a n ≤ 0 := by
  have key : ∀ m ≤ n, ∑ k ∈ Finset.range m, (a k - a (k + 1)) * G k + a m * G m ≤ 0 := by
    intro m
    induction m with
    | zero => intro _; simpa using mul_nonpos_of_nonpos_of_nonneg (ha 0 n.zero_le) h0
    | succ m ih =>
      intro hm
      have h2 := ih (by omega)
      have h3 := mul_nonpos_of_nonpos_of_nonneg (ha (m + 1) hm) (sub_nonneg.2 (hG m.le_succ))
      rw [Finset.sum_range_succ]
      linarith
  have h2 := key n le_rfl
  have h3 := mul_le_mul_of_nonpos_left h1 (ha n le_rfl)
  linarith

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}

/-- Integral of `β` against the mean square predictions of `S`, including the initial one. -/
def load (W : Walk μ N d) (β : ℝ → ℝ) (S : Ω → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (β (node N k) - β (node N (k + 1))) * W.Gam S k + β 1

/-- Correlation of a sign with the walk plus half its load. -/
def score (W : Walk μ N d) (β : ℝ → ℝ) (S : Ω → ℝ) : ℝ :=
  ∫ ω, S ω * W.pos N ω ∂μ + W.load β S / 2

variable {W : Walk μ N d} {S : Ω → ℝ} [IsProbabilityMeasure μ]

lemma load_le (hN : 0 < N) (h : W.Sign S) {δ : ℝ}
    (hb : ∀ k ≤ N, β (node N k) ≤ β' (node N k) + δ) : W.load β S ≤ W.load β' S + δ := by
  have a := abel (a := fun k => β (node N k) - β' (node N k) - δ) (G := W.Gam S)
    (fun j k hjk => Gam_mono h hjk) (Gam_nonneg _ _) (Gam_le S N) fun k hk => by linarith [hb k hk]
  simp only [node_end hN] at a
  have e : ∀ k, (β (node N k) - β' (node N k) - δ - (β (node N (k + 1)) - β' (node N (k + 1)) - δ)) *
      W.Gam S k = (β (node N k) - β (node N (k + 1))) * W.Gam S k -
        (β' (node N k) - β' (node N (k + 1))) * W.Gam S k := fun k => by ring
  simp only [e, Finset.sum_sub_distrib] at a
  unfold load
  linarith

lemma score_le_score (hN : 0 < N) (h : W.Sign S) {δ : ℝ}
    (hb : ∀ k ≤ N, β (node N k) ≤ β' (node N k) + δ) : W.score β S ≤ W.score β' S + δ / 2 := by
  have := load_le (W := W) hN h hb
  unfold score; linarith

lemma load_add (W : Walk μ N d) (β β' : ℝ → ℝ) (a b : ℝ) (S : Ω → ℝ) :
    W.load (fun t => a * β t + b * β' t) S = a * W.load β S + b * W.load β' S := by
  unfold load
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have : ∀ k, (a * β (node N k) + b * β' (node N k) - (a * β (node N (k + 1)) +
      b * β' (node N (k + 1)))) * W.Gam S k = a * ((β (node N k) - β (node N (k + 1))) * W.Gam S k) +
      b * ((β' (node N k) - β' (node N (k + 1))) * W.Gam S k) := fun k => by ring
  simp only [this, Finset.sum_add_distrib]
  ring

lemma load_const (W : Walk μ N d) (a : ℝ) (S : Ω → ℝ) : W.load (fun _ => a) S = a := by
  simp [load]

end Walk

section uniform
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {S : Ω → ℝ}
  [IsProbabilityMeasure μ]

lemma score_eq (hN : 0 < N) (W : Walk μ N (mesh N)) :
    W.score β S = W.worth (slope β N) S + β 1 / 2 := by
  unfold Walk.score Walk.load Walk.worth
  have : ∀ k, slope β N k * (mesh N k : ℝ≥0) / 2 * W.Gam S k =
      (β (node N k) - β (node N (k + 1))) * W.Gam S k * (1 / 2) := fun k => by
    rw [mesh_coe, slope_div hN]; ring
  simp only [this, ← Finset.sum_mul]
  ring

/-- Value of the recursion on a grid. -/
def level (β : ℝ → ℝ) (N : ℕ) : ℝ :=
  run (slope β N) (mesh N) (fun x => |x|) 0 N 0 + β 1 / 2

lemma score_le_level (h : Cone β) (hN : 0 < N) (W : Walk μ N (mesh N)) (hS : W.Sign S) :
    W.score β S ≤ level β N := by
  rw [score_eq hN, level]
  have := Walk.worth_le (l := slope β N) hS (slope_nonneg h N)
  linarith

/-- Mean square of the walk. -/
lemma pos_sq {d : ℕ → ℝ≥0} (W : Walk μ N d) {k : ℕ} (hk : k ≤ N) : MemLp (W.pos k) 2 μ ∧
    Measurable[W.G k] (W.pos k) ∧ ∫ ω, W.pos k ω ^ 2 ∂μ = ∑ i ∈ Finset.range k, (d i : ℝ) := by
  induction k with
  | zero =>
    have e : W.pos 0 = fun _ => 0 := by ext ω; simp [Walk.pos]
    rw [e]; exact ⟨memLp_const 0, measurable_const, by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hk' : k < N := by omega
    have e : W.pos (k + 1) = fun ω => W.pos k ω + W.g k ω := by
      ext ω; simp [Walk.pos, Finset.sum_range_succ]
    have g2 := W.g_memLp hk'
    refine ⟨by rw [e]; exact h1.add g2, ?_, ?_⟩
    · rw [e]; exact (h2.mono (W.mono k.le_succ) le_rfl).add (W.gm k hk')
    · have i1 : Integrable (fun ω => W.pos k ω * W.g k ω) μ := h1.integrable_mul g2
      have z : ∫ ω, W.pos k ω * W.g k ω ∂μ = 0 := by
        have a := (fresh (W.le k) h2 (W.g_meas hk') (W.gi k hk') (W.gl k hk')
          (Ψ := fun q : ℝ × ℝ => q.1 * q.2) (by fun_prop) i1).1
        rw [a]
        have : ∀ ω, ∫ x, W.pos k ω * x ∂(gau (d k)) = 0 := fun ω => by
          rw [integral_const_mul]; simp [gau]
        simp only [this, integral_zero]
      have e2 : ∀ ω, W.pos (k + 1) ω ^ 2 = W.pos k ω ^ 2 + 2 * (W.pos k ω * W.g k ω) + W.g k ω ^ 2 :=
        fun ω => by rw [e]; ring
      simp only [e2]
      have i2 : Integrable (fun ω => W.pos k ω ^ 2 + 2 * (W.pos k ω * W.g k ω)) μ :=
        h1.integrable_sq.add (i1.const_mul 2)
      rw [integral_add i2 g2.integrable_sq, integral_add h1.integrable_sq (i1.const_mul 2),
        integral_const_mul, z, h3, W.g_sq hk', Finset.sum_range_succ]
      ring

lemma score_bound (h : Cone β) (hN : 0 < N) (W : Walk μ N (mesh N)) (hS : W.Sign S) :
    W.score β S ≤ 1 + β 0 := by
  obtain ⟨h1, _, h3⟩ := pos_sq W le_rfl
  have h4 : ∑ i ∈ Finset.range N, ((mesh N i : ℝ≥0) : ℝ) = 1 := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [this]
  have a : ∫ ω, S ω * W.pos N ω ∂μ ≤ ∫ ω, (1 / 2 + 1 / 2 * W.pos N ω ^ 2) ∂μ := by
    refine integral_mono (Walk.sign_int hS (h1.integrable (by norm_num)))
      ((integrable_const _).add (h1.integrable_sq.const_mul _)) fun ω => ?_
    have := hS.sq ω
    nlinarith [sq_nonneg (S ω - W.pos N ω)]
  rw [integral_add (integrable_const _) (h1.integrable_sq.const_mul _), integral_const_mul, h3, h4]
    at a
  simp only [integral_const, probReal_univ, one_smul] at a
  have b := Walk.load_le (W := W) (β := β) (β' := fun _ => β 0) (δ := 0) hN hS fun k _ => by
    rw [add_zero]; exact h.le_zero (node_mem _ _)
  rw [Walk.load_const] at b
  have := h.nonneg (left_mem_Icc.2 zero_le_one)
  unfold Walk.score
  linarith

end uniform

/-- Interpolation of `β` on the grid of size `K`. -/
def chord (β : ℝ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  β (node K ⌊t * K⌋₊) - (t - ⌊t * K⌋₊ / K) * slope β K ⌊t * K⌋₊

lemma chord_node {K M : ℕ} (hK : 0 < K) (hM : 0 < M) {j : ℕ} (hj : j ≤ K * M) :
    chord β K (node (K * M) j) =
      β (node K (j / M)) - ((j : ℝ) / (K * M) - (j / M : ℕ) / K) * slope β K (j / M) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : node (K * M) j = j / (K * M) := by rw [node_of_le hj]; push_cast; rfl
  have f : ⌊(j : ℝ) / (K * M) * K⌋₊ = j / M := by
    have e2 : (j : ℝ) / (K * M) * K = j / M := by field_simp
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    rw [e2, Nat.floor_eq_iff (by positivity)]
    refine ⟨Nat.cast_div_le, ?_⟩
    rw [div_lt_iff₀ hM0]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hM).1 (Nat.lt_succ_self (j / M))
  rw [chord, e, f]

lemma chord_step {K M : ℕ} (hK : 0 < K) (hM : 0 < M) {j : ℕ} (hj : j < K * M) :
    chord β K (node (K * M) j) - chord β K (node (K * M) (j + 1)) =
      slope β K (j / M) * (1 / (K * M : ℕ)) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [chord_node hK hM hj.le, chord_node hK hM hj]
  by_cases h : M ∣ j + 1
  · have h1 : (j + 1) / M = j / M + 1 := Nat.succ_div_of_dvd h
    rw [h1]
    have h2 : (j : ℝ) + 1 = M * ((j / M : ℕ) + 1) := by
      have := Nat.mul_div_cancel' h
      rw [h1] at this
      exact_mod_cast this.symm
    have h3 := slope_div (β := β) hK (j / M)
    have h4 : β (node K (j / M + 1)) = β (node K (j / M)) - slope β K (j / M) * (1 / K) := by
      linarith
    have h5 : (((j + 1 : ℕ) : ℝ) / (K * M) - ((j / M + 1 : ℕ) : ℝ) / K) = 0 := by
      push_cast; rw [h2]; field_simp; ring
    have h6 : (j : ℝ) = M * ((j / M : ℕ) + 1) - 1 := by linarith
    rw [h5, h4, zero_mul, sub_zero]
    generalize ((j / M : ℕ) : ℝ) = q at h6 ⊢
    rw [h6]; push_cast; field_simp; ring
  · have h1 : (j + 1) / M = j / M := Nat.succ_div_of_not_dvd h
    rw [h1]; push_cast; field_simp; ring

lemma chord_le (h : Cone β) {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chord β K t ≤ β t ∧ β (node K (⌊t * K⌋₊ + 1)) ≤ chord β K t := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set k := ⌊t * K⌋₊ with hk
  have h1 : (k : ℝ) ≤ t * K := Nat.floor_le (mul_nonneg ht.1 hK'.le)
  have h2 : t * K < k + 1 := Nat.lt_floor_add_one _
  set θ := t * K - k
  have e : chord β K t = (1 - θ) * β (node K k) + θ * β (node K (k + 1)) := by
    rw [chord, ← hk, slope]; simp only [θ]; field_simp; ring
  have a := h.anti (node_mem K k) (node_mem K (k + 1)) (node_mono K k.le_succ)
  have θ0 : 0 ≤ θ := by simp only [θ]; linarith
  have θ1 : 0 ≤ 1 - θ := by simp only [θ]; linarith
  refine ⟨?_, by rw [e]; nlinarith⟩
  rcases ht.2.eq_or_lt with h3 | h3
  · have : k = K := by rw [hk, h3, one_mul, Nat.floor_natCast]
    have h4 : θ = 0 := by simp only [θ]; rw [this, h3]; ring
    rw [e, h4, this, node_end hK, h3]; simp
  · have h4 : k + 1 ≤ K := by
      have : (k : ℝ) < K := h1.trans_lt (by nlinarith)
      exact_mod_cast this
    have b := h.conc.2 (node_mem K k) (node_mem K (k + 1)) θ1 θ0 (by ring)
    rw [e]
    simp only [smul_eq_mul] at b
    refine b.trans (le_of_eq ?_)
    congr 1
    rw [node_of_le (by omega), node_of_le h4]; push_cast
    simp only [θ]; field_simp; ring

/-- Interpolants on fine grids are uniformly close. -/
lemma le_chord (h : Cone β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K0 : ℕ, ∀ K ≥ K0, 0 < K → ∀ t ∈ Icc (0 : ℝ) 1, β t ≤ chord β K t + δ := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous h.cont
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨r, hr, hu⟩ := hu δ hδ
  obtain ⟨K0, hK0⟩ := exists_nat_gt (1 / r)
  refine ⟨K0, fun K hK h0 t ht => ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast h0
  have hKr : 1 / (K : ℝ) < r := by
    rw [div_lt_comm₀ hK' hr]
    exact hK0.trans_le (by exact_mod_cast hK)
  have a := (chord_le h h0 ht).2
  set k := ⌊t * K⌋₊
  have h1 : (k : ℝ) ≤ t * K := Nat.floor_le (mul_nonneg ht.1 hK'.le)
  have h2 : t * K < k + 1 := Nat.lt_floor_add_one _
  have b := hu t ht (node K (k + 1)) (node_mem _ _) (by
    refine lt_of_le_of_lt ?_ hKr
    rw [Real.dist_eq, abs_le]
    have h3 : t ≤ node K (k + 1) := le_min (by
      rw [le_div_iff₀ hK']; push_cast; exact h2.le) ht.2
    have h4 : node K (k + 1) ≤ t + 1 / K := (min_le_left _ _).trans (by
      rw [div_le_iff₀ hK', add_mul, one_div, inv_mul_cancel₀ hK'.ne']; push_cast; linarith)
    constructor <;> linarith)
  rw [Real.dist_eq] at b
  linarith [(abs_lt.1 b).2]

section refine
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {K M : ℕ} {S : Ω → ℝ}
  [IsProbabilityMeasure μ]

lemma score_chord (hK : 0 < K) (hM : 0 < M) (W : Walk μ (K * M) (mesh (K * M))) :
    W.score (chord β K) S = W.worth (fun j => slope β K (j / M)) S + β 1 / 2 := by
  have e1 : chord β K 1 = β 1 := by
    have := chord_node (β := β) hK hM (j := K * M) le_rfl
    rw [node_end (Nat.mul_pos hK hM), Nat.mul_div_cancel _ hM, node_end hK] at this
    rw [this]
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have : ((K * M : ℕ) : ℝ) / (K * M) - (K : ℝ) / K = 0 := by push_cast; field_simp; ring
    rw [this]; ring
  unfold Walk.score Walk.load Walk.worth
  rw [e1, add_div, add_assoc, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [chord_step hK hM (Finset.mem_range.1 hj), mesh_coe]
  ring

lemma score_chord_le (h : Cone β) (hK : 0 < K) (hM : 0 < M) (W : Walk μ (K * M) (mesh (K * M)))
    (hS : W.Sign S) : W.score (chord β K) S ≤ W.score β S := by
  have := Walk.score_le_score (W := W) (β := chord β K) (β' := β) (δ := 0) (Nat.mul_pos hK hM) hS
    fun k _ => by rw [add_zero]; exact (chord_le h hK (node_mem _ _)).1
  linarith

lemma run_chord (h : Cone β) (hM : 0 < M) :
    run (fun j => slope β K (j / M)) (mesh (K * M)) (fun x => |x|) 0 (K * M) =
      run (slope β K) (mesh K) (fun x => |x|) 0 K := by
  have h1 := run_split (l := slope β K) (d := mesh K) (slope_nonneg h K) lip_abs.short hM K 0
  rw [zero_mul] at h1
  rw [← h1]
  congr 1
  ext j; simp [mesh, mul_comm, div_eq_mul_inv]

lemma score_chord_le_level (h : Cone β) (hK : 0 < K) (hM : 0 < M)
    (W : Walk μ (K * M) (mesh (K * M))) (hS : W.Sign S) :
    W.score (chord β K) S ≤ level β K := by
  rw [score_chord hK hM, level, ← run_chord h hM]
  have := Walk.worth_le (l := fun j => slope β K (j / M)) hS fun j => slope_nonneg h K _
  linarith

end refine

/-- Signs nearly attain the recursion on fine grids. -/
theorem near_level (h : Cone β) {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ M ≥ M0, 0 < M → ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (W : Walk μ (K * M) (mesh (K * M))),
      ∃ S, W.Sign S ∧ level β K - ε ≤ W.score (chord β K) S := by
  obtain ⟨M0, hM0⟩ := reach hK (slope_nonneg h K) hε
  refine ⟨M0, fun M hM hM1 Ω _ μ _ W => ?_⟩
  obtain ⟨p, hp, hb, hr⟩ := hM0 M hM hM1
  have hl : ∀ j, 0 ≤ slope β K (j / M) := fun j => slope_nonneg h K _
  have hw := Walk.feed_control (W := W) (l := fun j => slope β K (j / M))
    (fun k => (hp k).measurable) hb
  have a := hr W
  have b := Walk.worth_sgn (W := W) hl hw
  refine ⟨_, Walk.sgn_sign (Walk.path_meas (l := fun j => slope β K (j / M)) (y := 0) hw le_rfl), ?_⟩
  rw [score_chord hK hM1, level]
  linarith

/-- Value of the sign problem at `β`, the least upper bound of the scores of all signs of all
finite Gaussian walks with equal steps on the unit interval. -/
def value (β : ℝ → ℝ) : ℝ :=
  sSup {v | ∃ N, 0 < N ∧ ∃ S, (canon N (mesh N)).Sign S ∧ v = (canon N (mesh N)).score β S}

lemma value_bdd (h : Cone β) : BddAbove
    {v | ∃ N, 0 < N ∧ ∃ S, (canon N (mesh N)).Sign S ∧ v = (canon N (mesh N)).score β S} :=
  ⟨1 + β 0, by rintro v ⟨N, hN, S, hS, rfl⟩; exact score_bound h hN _ hS⟩

lemma score_le_value' (h : Cone β) {N : ℕ} (hN : 0 < N) {S} (hS : (canon N (mesh N)).Sign S) :
    (canon N (mesh N)).score β S ≤ value β := le_csSup (value_bdd h) ⟨N, hN, S, hS, rfl⟩

lemma one_sign {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
    (W : Walk μ N d) : W.Sign fun _ => 1 := ⟨measurable_const, fun _ => Or.inl rfl⟩

lemma value_near (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ N, 0 < N ∧ value β - ε ≤ level β N := by
  obtain ⟨v, ⟨N, hN, S, hS, rfl⟩, h1⟩ := exists_lt_of_lt_csSup
    (s := {v | ∃ N, 0 < N ∧ ∃ S, (canon N (mesh N)).Sign S ∧ v = (canon N (mesh N)).score β S})
    ⟨_, 1, one_pos, _, one_sign _, rfl⟩ (sub_lt_self (value β) hε)
  exact ⟨N, hN, h1.le.trans (score_le_level h hN _ hS)⟩

theorem level_le_value (h : Cone β) {K : ℕ} (hK : 0 < K) : level β K ≤ value β := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M0, hM0⟩ := near_level h hK hε
  obtain ⟨S, hS, h1⟩ := hM0 (M0 + 1) (by omega) (by omega) (canon (K * (M0 + 1)) (mesh (K * (M0 + 1))))
  have h2 := score_chord_le h hK (by omega) _ hS
  have h3 := score_le_value' h (Nat.mul_pos hK (by omega)) hS
  linarith

theorem score_le_value (h : Cone β) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (W : Walk μ N (mesh N)) {S : Ω → ℝ}
    (hS : W.Sign S) : W.score β S ≤ value β :=
  (score_le_level h hN W hS).trans (level_le_value h hN)

/-- Nearly optimal signs exist on all fine refinements of some grid. -/
theorem near_value (h : Cone β) {ε : ℝ} (hε : 0 < ε) : ∃ N, 0 < N ∧ ∃ M0 : ℕ, ∀ M ≥ M0, 0 < M →
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (W : Walk μ (N * M) (mesh (N * M))), ∃ S, W.Sign S ∧ value β - ε ≤ W.score β S := by
  obtain ⟨N, hN, h1⟩ := value_near h (half_pos hε)
  obtain ⟨M0, hM0⟩ := near_level h hN (half_pos hε)
  refine ⟨N, hN, M0, fun M hM hM1 Ω _ μ _ W => ?_⟩
  obtain ⟨S, hS, h2⟩ := hM0 M hM hM1 W
  exact ⟨S, hS, by linarith [score_chord_le h hN hM1 W hS]⟩

end GaussianRounds

#print axioms GaussianRounds.near_value
#print axioms GaussianRounds.score_le_value
