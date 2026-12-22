import RoundCells
import RoundAnchor
import RoundUpper

/-! The loss of a delayed displacement on a fine grid, when its predictions are known to be good only
at the cuts of a finite set. Prices that are constant on cells lose twice on each cell: in the budget and
in the pairing with the sign. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

/-- Reciprocal price at a grid time. -/
def rat (R : ℝ → ℝ) (n i : ℕ) : ℝ := R (node n i)

lemma rat_pos (h : Rate R) (h1 : 0 < R 1) (n i : ℕ) : R 1 ≤ rat R n i ∧ 0 < rat R n i :=
  low_price h h1 (node_mem n i)

lemma rat_anti (h : Rate R) (n : ℕ) {i j : ℕ} (hij : i ≤ j) : rat R n j ≤ rat R n i :=
  h.toCone.anti (node_mem n i) (node_mem n j) (node_mono n hij)

lemma rat_le (h : Rate R) (n i : ℕ) : rat R n i ≤ R 0 := by
  have := rat_anti h n (Nat.zero_le i)
  rwa [rat, rat, node_zero] at this

lemma inv_rat (h : Rate R) (h1 : 0 < R 1) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    1 / rat R n i ≤ 1 / rat R n j :=
  one_div_le_one_div_of_le (rat_pos h h1 n j).2 (rat_anti h n hij)

/-- Lower sums of the price. -/
lemma lower_sum (h : Rate R) (h1 : 0 < R 1) {n : ℕ} (hn : 0 < n) :
    1 / (n : ℝ) * ∑ l ∈ Finset.range n, 1 / rat R n l ≤ ∫ t in (0 : ℝ)..1, 1 / R t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∑ k ∈ Finset.range n, ∫ t in (k / n : ℝ)..((k + 1 : ℕ) / n : ℝ), 1 / R t =
      ∫ t in ((0 : ℕ) / n : ℝ)..((n : ℕ) / n : ℝ), 1 / R t := by
    refine intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k / n : ℝ))
      fun k hk => h.inv.mono_set ?_
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by gcongr; omega)]
    refine Icc_subset_Icc (by positivity) ((div_le_one n0).2 ?_)
    exact_mod_cast hk
  rw [Nat.cast_zero, zero_div, div_self n0.ne'] at e
  rw [← e, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have len : ((k + 1 : ℕ) / n : ℝ) - k / n = 1 / n := by push_cast; ring
  have kk : (k / n : ℝ) ≤ ((k + 1 : ℕ) / n : ℝ) := by gcongr; omega
  have k1 : ((k + 1 : ℕ) / n : ℝ) ≤ 1 := (div_le_one n0).2 (by exact_mod_cast hk)
  rw [← len, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on kk (by simp) (h.inv.mono_set ?_) fun t ht => ?_
  · rw [uIcc_of_le zero_le_one, uIcc_of_le kk]
    exact Icc_subset_Icc (by positivity) k1
  · have t0 : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ht.1, ht.2.trans k1⟩
    refine one_div_le_one_div_of_le (low_price h h1 t0).2 ?_
    refine h.toCone.anti (node_mem n k) t0 ?_
    rw [node_of_le hk.le]; exact ht.1

section walk
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

/-- A displacement whose predictions are good at the cuts of `P`, up to `δ`. -/
structure Paced (W : Walk μ n (mesh n)) (P : Finset ℕ) (u δ : ℝ) (D : Ω → ℝ) : Prop where
  zero : 0 ∈ P
  last : n ∈ P
  le : ∀ p ∈ P, p ≤ n
  lp : MemLp D 2 μ
  meas : Measurable[W.G n] D
  tot : ∫ ω, D ω ^ 2 ∂μ ≤ u ^ 2
  err : ∀ i ∈ P, i < n →
    ∫ ω, (D ω - (μ[D|W.G i]) ω) ^ 2 ∂μ ≤ u ^ 2 / n * (n - aft P n i) + δ

variable {W : Walk μ n (mesh n)} {P : Finset ℕ} {δ : ℝ} {D : Ω → ℝ}

/-- Both losses of a set of cuts. -/
def cells (u : ℝ) (R : ℝ → ℝ) (P : Finset ℕ) (n : ℕ) (G : ℕ → ℝ) : ℝ :=
  u ^ 2 / n * ∑ l ∈ Finset.range n, (1 / rat R n l - 1 / rat R n (bef P l)) +
    ∑ i ∈ Finset.range n, (rat R n (i + 1) - rat R n (aft P n i)) * (G (i + 1) - G i)

/-- **Loss of a delayed displacement.** -/
theorem paced_loss (h : Rate R) (h1 : 0 < R 1) (hn : 0 < n) (hδ : 0 ≤ δ) (hD : Paced W P u δ D) :
    ∃ S, W.Sign S ∧ 2 * ∫ ω, |W.pos n ω + D ω| ∂μ + 2 * (value R - W.score R S) +
      cells u R P n (W.Gam S) ≤ 2 * total u R + δ / R 1 := by
  set S : Ω → ℝ := fun ω => sgn (W.pos n ω + D ω)
  have hS : W.Sign S := Walk.sgn_sign ((Walk.pos_meas le_rfl).add hD.meas)
  refine ⟨S, hS, ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have iP : Integrable (W.pos n) μ := (Walk.pos_memLp le_rfl).integrable (by norm_num)
  have iD : Integrable D μ := hD.lp.integrable (by norm_num)
  have a1 : ∫ ω, |W.pos n ω + D ω| ∂μ = ∫ ω, S ω * W.pos n ω ∂μ + ∫ ω, S ω * D ω ∂μ := by
    rw [← integral_add (Walk.sign_int hS iP) (Walk.sign_int hS iD)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [S]
    rw [← mul_add, Walk.sgn_mul]
  set κ : ℕ → ℝ := fun i => 1 / rat R n i with hκ
  have κm : ∀ i j, i ≤ j → κ i ≤ κ j := fun i j hij => inv_rat h h1 n hij
  have κ0 : ∀ i, 0 < κ i := fun i => one_div_pos.2 (rat_pos h h1 n i).2
  have a2 := Walk.dual_start (MemLp.of_bound hS.meas'.aestronglyMeasurable 1
    (Eventually.of_forall hS.le)) hD.lp hD.meas (k := fun i => κ (aft P n i)) (fun i => κ0 _) (κ0 0)
  have a3 := cell_cost hD.zero hD.last hD.le (κ0 0).le κm (w := u ^ 2 / n) (by positivity) hδ
    (v := ∫ ω, D ω ^ 2 ∂μ) (by rw [div_mul_cancel₀ _ n0.ne']; exact hD.tot) hD.err
  simp only [Walk.power_sign hS, hκ, one_div_one_div] at a2 a3
  have a4 : 1 / rat R n n = 1 / R 1 := by rw [rat, node_end hn]
  have a5 : ∀ M, rat R n 0 * W.Gam S 0 +
      ∑ i ∈ Finset.range M, rat R n (i + 1) * (W.Gam S (i + 1) - W.Gam S i) =
      ∑ i ∈ Finset.range M, (rat R n i - rat R n (i + 1)) * W.Gam S i + rat R n M * W.Gam S M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have a6 := a5 n
  have e1 : rat R n n = R 1 := by rw [rat, node_end hn]
  rw [Walk.Gam_end hS hS.meas, mul_one, e1] at a6
  have a7 : W.load R S = rat R n 0 * W.Gam S 0 +
      ∑ i ∈ Finset.range n, rat R n (i + 1) * (W.Gam S (i + 1) - W.Gam S i) := by rw [a6]; rfl
  have a8 := mul_le_mul_of_nonneg_left (lower_sum h h1 hn) (sq_nonneg u)
  have a9 : ∑ i ∈ Finset.range n, (rat R n (i + 1) - rat R n (aft P n i)) *
      (W.Gam S (i + 1) - W.Gam S i) =
      ∑ i ∈ Finset.range n, rat R n (i + 1) * (W.Gam S (i + 1) - W.Gam S i) -
        ∑ i ∈ Finset.range n, rat R n (aft P n i) * (W.Gam S (i + 1) - W.Gam S i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have a10 : u ^ 2 * (1 / (n : ℝ) * ∑ l ∈ Finset.range n, 1 / rat R n l) =
      u ^ 2 / n * ∑ l ∈ Finset.range n, 1 / rat R n l := by ring
  rw [a10] at a8
  rw [a4] at a3
  have a11 : δ * (1 / R 1) = δ / R 1 := by ring
  rw [a11] at a3
  unfold cells total Walk.score
  rw [a9, a7, Finset.sum_sub_distrib, mul_sub, a1]
  linarith

/-- More cuts lose less. -/
lemma cells_refine (h : Rate R) (h1 : 0 < R 1) {P' : Finset ℕ} (hP : P ⊆ P') (h0 : 0 ∈ P)
    (hn : n ∈ P) {G : ℕ → ℝ} (hG : ∀ i, G i ≤ G (i + 1)) : cells u R P' n G ≤ cells u R P n G := by
  unfold cells
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hG i)))
  · linarith [inv_rat h h1 n (bef_refine hP h0 l)]
  · linarith [rat_anti h n (aft_refine hP hn i)]

/-- Orthogonal increments of the predictions of a square integrable variable. -/
lemma power_step {T : Ω → ℝ} (hT : MemLp T 2 μ) (j : ℕ) :
    ∫ ω, ((μ[T|W.G (j + 1)]) ω - (μ[T|W.G j]) ω) ^ 2 ∂μ = W.power T (j + 1) - W.power T j := by
  have m : ∀ j, MemLp (μ[T|W.G j]) 2 μ := fun j => hT.condExp (by norm_num)
  have s : ∀ j, StronglyMeasurable[W.G j] (μ[T|W.G j]) := fun j => stronglyMeasurable_condExp
  have c1 := Walk.cond_mul (W.le (j + 1)) hT (m j) ((s j).mono (W.mono j.le_succ))
  have c2 := Walk.cond_mul (W.le j) hT (m j) (s j)
  have q : ∀ ω, ((μ[T|W.G (j + 1)]) ω - (μ[T|W.G j]) ω) ^ 2 = (μ[T|W.G (j + 1)]) ω ^ 2 -
      2 * ((μ[T|W.G j]) ω * (μ[T|W.G (j + 1)]) ω) + (μ[T|W.G j]) ω ^ 2 := fun ω => by ring
  have i1 : Integrable (fun ω => 2 * ((μ[T|W.G j]) ω * (μ[T|W.G (j + 1)]) ω)) μ :=
    ((m j).integrable_mul (m (j + 1))).const_mul 2
  have i2 : Integrable (fun ω => (μ[T|W.G (j + 1)]) ω ^ 2 -
      2 * ((μ[T|W.G j]) ω * (μ[T|W.G (j + 1)]) ω)) μ := (m _).integrable_sq.sub i1
  simp only [q]
  rw [integral_add i2 (m j).integrable_sq, integral_sub (m _).integrable_sq i1, integral_const_mul,
    ← c1, c2]
  simp only [Walk.power, pow_two]; ring

lemma power_le {T : Ω → ℝ} (hT : MemLp T 2 μ) (j : ℕ) : W.power T j ≤ ∫ ω, T ω ^ 2 ∂μ := by
  have m : MemLp (μ[T|W.G j]) 2 μ := hT.condExp (by norm_num)
  have c := Walk.cond_mul (W.le j) hT m stronglyMeasurable_condExp
  have i1 : Integrable (fun ω => 2 * ((μ[T|W.G j]) ω * T ω)) μ := (m.integrable_mul hT).const_mul 2
  have a : 0 ≤ ∫ ω, (T ω - (μ[T|W.G j]) ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have q : ∀ ω, (T ω - (μ[T|W.G j]) ω) ^ 2 =
      T ω ^ 2 - 2 * ((μ[T|W.G j]) ω * T ω) + (μ[T|W.G j]) ω ^ 2 := fun ω => by ring
  have i2 : Integrable (fun ω => T ω ^ 2 - 2 * ((μ[T|W.G j]) ω * T ω)) μ := hT.integrable_sq.sub i1
  simp only [q] at a
  rw [integral_add i2 m.integrable_sq, integral_sub hT.integrable_sq i1, integral_const_mul, c] at a
  simp only [Walk.power, pow_two] at a ⊢; linarith

/-- **Close signs have close increments**, weighted by small numbers. -/
theorem switch {S T : Ω → ℝ} (hS : W.Sign S) (hT : W.Sign T) {r : ℕ → ℝ} {ρ θ : ℝ} {m : ℕ}
    (hr : ∀ i < m, 0 ≤ r i ∧ r i ≤ ρ) (hρ : 0 ≤ ρ) (hθ : 0 < θ) :
    (1 - θ) * ∑ i ∈ Finset.range m, r i * (W.Gam T (i + 1) - W.Gam T i) ≤
      ∑ i ∈ Finset.range m, r i * (W.Gam S (i + 1) - W.Gam S i) +
        ρ / θ * (4 * μ.real {ω | S ω ≠ T ω}) := by
  have lS : MemLp S 2 μ := .of_bound hS.meas'.aestronglyMeasurable 1 (Eventually.of_forall hS.le)
  have lT : MemLp T 2 μ := .of_bound hT.meas'.aestronglyMeasurable 1 (Eventually.of_forall hT.le)
  have lQ : MemLp (S - T) 2 μ := lS.sub lT
  have e4 : ∫ ω, (S - T) ω ^ 2 ∂μ = 4 * μ.real {ω | S ω ≠ T ω} := by
    have ms : MeasurableSet {ω | S ω ≠ T ω} :=
      (measurableSet_eq_fun hS.meas' hT.meas').compl
    have e : ∀ ω, (S - T) ω ^ 2 = ({ω | S ω ≠ T ω} : Set Ω).indicator (fun _ => (4 : ℝ)) ω := by
      intro ω
      by_cases hω : S ω = T ω
      · rw [indicator_of_notMem (by simpa using hω), Pi.sub_apply, hω]; norm_num
      · rw [indicator_of_mem (by simpa using hω), Pi.sub_apply]
        rcases hS.val ω with a | a <;> rcases hT.val ω with b | b <;> rw [a, b] at hω ⊢ <;>
          first | exact absurd rfl hω | norm_num
    simp only [e]
    rw [integral_indicator_const _ ms, smul_eq_mul, mul_comm]
  have one : ∀ i, (1 - θ) * (W.Gam T (i + 1) - W.Gam T i) - 1 / θ *
      (W.power (S - T) (i + 1) - W.power (S - T) i) ≤ W.Gam S (i + 1) - W.Gam S i := fun i => by
    rw [← Walk.power_sign hT, ← Walk.power_sign hT, ← Walk.power_sign hS, ← Walk.power_sign hS,
      ← power_step lT, ← power_step lS, ← power_step lQ, ← integral_const_mul, ← integral_const_mul]
    have i1 : ∀ {X : Ω → ℝ}, MemLp X 2 μ →
        Integrable (fun ω => ((μ[X|W.G (i + 1)]) ω - (μ[X|W.G i]) ω) ^ 2) μ := fun hX =>
      ((hX.condExp (by norm_num)).sub (hX.condExp (by norm_num))).integrable_sq
    rw [← integral_sub ((i1 lT).const_mul _) ((i1 lQ).const_mul _)]
    refine integral_mono_ae (((i1 lT).const_mul _).sub ((i1 lQ).const_mul _)) (i1 lS) ?_
    have c := fun j => condExp_sub (hS.int) (hT.int) (W.G j)
    filter_upwards [c (i + 1), c i] with ω h2 h3
    rw [h2, h3]
    simp only [Pi.sub_apply]
    set a := (μ[S|W.G (i + 1)]) ω
    set b := (μ[S|W.G i]) ω
    set a' := (μ[T|W.G (i + 1)]) ω
    set b' := (μ[T|W.G i]) ω
    have k : 0 ≤ θ * ((a' - b') + 1 / θ * (a - a' - (b - b'))) ^ 2 + (a - a' - (b - b')) ^ 2 := by
      positivity
    have k2 : θ * ((a' - b') + 1 / θ * (a - a' - (b - b'))) ^ 2 = θ * (a' - b') ^ 2 +
        2 * (a' - b') * (a - a' - (b - b')) + 1 / θ * (a - a' - (b - b')) ^ 2 := by
      field_simp; ring
    rw [k2] at k
    nlinarith
  have qm : ∀ i, 0 ≤ W.power (S - T) (i + 1) - W.power (S - T) i := fun i => by
    rw [← power_step lQ]; exact integral_nonneg fun _ => sq_nonneg _
  have tel : ∑ i ∈ Finset.range m, (W.power (S - T) (i + 1) - W.power (S - T) i) ≤
      4 * μ.real {ω | S ω ≠ T ω} := by
    rw [Finset.sum_range_sub, ← e4]
    have a : 0 ≤ W.power (S - T) 0 := integral_nonneg fun _ => sq_nonneg _
    linarith [power_le (W := W) lQ m]
  have st : ∀ i ∈ Finset.range m, (1 - θ) * (r i * (W.Gam T (i + 1) - W.Gam T i)) ≤
      r i * (W.Gam S (i + 1) - W.Gam S i) +
        ρ / θ * (W.power (S - T) (i + 1) - W.power (S - T) i) := fun i hi => by
    obtain ⟨r0, r1⟩ := hr i (Finset.mem_range.1 hi)
    have a := mul_le_mul_of_nonneg_left (one i) r0
    have b := mul_le_mul_of_nonneg_right r1 (mul_nonneg (one_div_pos.2 hθ).le (qm i))
    have e : ρ * (1 / θ * (W.power (S - T) (i + 1) - W.power (S - T) i)) =
        ρ / θ * (W.power (S - T) (i + 1) - W.power (S - T) i) := by ring
    linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum st).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left tel (by positivity))

end walk

end GaussianRounds
