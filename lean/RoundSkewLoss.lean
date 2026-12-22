import RoundRise
import RoundPaced
import RoundUneven
import RoundLower

/-! The loss of a delayed displacement for the skew score of unequal groups. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

/-- Largest change of a mean square prediction under standardization. -/
def widen (θ : ℝ) : ℝ :=
  (Real.cosh θ ^ 2 - 1) + 2 * Real.cosh θ * |Real.sinh θ| + Real.sinh θ ^ 2

lemma widen_nonneg (θ : ℝ) : 0 ≤ widen θ := by
  have a := Real.one_le_cosh θ
  have b : 0 ≤ 2 * Real.cosh θ * |Real.sinh θ| := by positivity
  unfold widen
  nlinarith [sq_nonneg (Real.sinh θ)]

/-- Difference of the skew score and the absolute score at small parameters. -/
def slack (R : ℝ → ℝ) (θ y : ℝ) : ℝ := (Real.cosh θ - 1) + |y| * (Real.cosh θ + |Real.sinh θ|) +
  R 0 / 2 * widen θ

section walk
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {W : Walk μ n (mesh n)} {P : Finset ℕ} {δ : ℝ} {D : Ω → ℝ}

/-- A sign collects at most one from the walk. -/
lemma sign_pos (hn : 0 < n) {S : Ω → ℝ} (hS : W.Sign S) : ∫ ω, S ω * W.pos n ω ∂μ ≤ 1 := by
  obtain ⟨h1, _, h3⟩ := pos_sq W le_rfl
  have h4 : ∑ i ∈ Finset.range n, ((mesh n i : ℝ≥0) : ℝ) = 1 := by
    have := mesh_sum (N := n) (Nat.zero_le n)
    rw [Finset.range_eq_Ico, this, Nat.cast_zero, sub_zero, div_self (by exact_mod_cast hn.ne')]
  rw [h4] at h3
  have a : ∫ ω, S ω * W.pos n ω ∂μ ≤ ∫ ω, (1 / 2 + 1 / 2 * W.pos n ω ^ 2) ∂μ := by
    refine integral_mono (Walk.sign_int hS (h1.integrable (by norm_num)))
      ((integrable_const _).add (h1.integrable_sq.const_mul _)) fun ω => ?_
    have b := hS.le ω
    simp only
    nlinarith [sq_nonneg (S ω - W.pos n ω), sq_abs (S ω), abs_nonneg (S ω)]
  rw [integral_add (integrable_const _) (h1.integrable_sq.const_mul _), integral_const_mul, h3] at a
  simp only [integral_const, probReal_univ, smul_eq_mul] at a
  linarith

lemma std_widen {S : Ω → ℝ} (hS : W.Sign S) (θ : ℝ) (i : ℕ) :
    ∫ ω, Walk.std θ (W.pred S i) ω ^ 2 ∂μ ≤ W.Gam S i + widen θ := by
  have c1 := Real.one_le_cosh θ
  have bS : ∀ ω, ‖S ω‖ ≤ 1 := hS.le
  have b5 : |∫ ω, S ω ∂μ| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall bS)
    simpa using this
  have g1 : W.Gam S i ≤ 1 := by
    rw [← Walk.power_sign hS]
    refine (power_le (MemLp.of_bound hS.meas'.aestronglyMeasurable 1 (Eventually.of_forall bS)) i).trans ?_
    have : ∀ ω, S ω ^ 2 = 1 := fun ω => by rcases hS.val ω with e | e <;> rw [e] <;> norm_num
    simp [this]
  have g2 : -(2 * Real.cosh θ * Real.sinh θ * ∫ ω, S ω ∂μ) ≤ 2 * Real.cosh θ * |Real.sinh θ| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.cosh θ)]
    exact mul_le_of_le_one_right (by positivity) b5
  have g3 := mul_le_mul_of_nonneg_left g1 (by nlinarith : 0 ≤ Real.cosh θ ^ 2 - 1)
  rw [Walk.std_sq hS, widen]
  linarith

/-- **Loss of a delayed displacement for unequal groups.** -/
theorem skew_loss (h : Rate R) (h1 : 0 < R 1) (hn : 0 < n) (hδ : 0 ≤ δ) (hD : Paced W P u δ D)
    (θ y : ℝ) : ∃ S, W.Sign S ∧ ∃ V, V ≤ run (slope R n) (mesh n) (skew θ) 0 n y + R 1 / 2 ∧
      V ≤ W.score R S + slack R θ y ∧
      2 * ∫ ω, skew θ (W.pos n ω + D ω + (y + R 1 * Real.sinh θ)) ∂μ + 2 * (value R - V) +
        cells u R P n (W.Gam S) ≤ 2 * total u R + δ / R 1 := by
  set c := Real.cosh θ
  set r := Real.sinh θ
  have c1 : 1 ≤ c := Real.one_le_cosh θ
  have cs : c ^ 2 = r ^ 2 + 1 := Real.cosh_sq θ
  set ξ := y + R 1 * r with hξ
  set S : Ω → ℝ := fun ω => sgn (W.pos n ω + D ω + ξ)
  have hS : W.Sign S := Walk.sgn_sign (((Walk.pos_meas le_rfl).add hD.meas).add_const ξ)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set T := Walk.std θ S with hT
  have mT : Measurable T := (hS.meas'.const_mul _).sub_const _
  have bT : ∀ ω, ‖T ω‖ ≤ c + |r| := fun ω => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.cosh_pos θ)]
    have := mul_le_mul_of_nonneg_left (hS.le ω) (Real.cosh_pos θ).le
    linarith
  have lT : MemLp T 2 μ := MemLp.of_bound mT.aestronglyMeasurable _ (Eventually.of_forall bT)
  have ig : ∀ {F : Ω → ℝ}, Integrable F μ → Integrable (fun ω => T ω * F ω) μ := fun hF =>
    hF.bdd_mul mT.aestronglyMeasurable (Eventually.of_forall bT)
  have iP : Integrable (W.pos n) μ := (Walk.pos_memLp le_rfl).integrable (by norm_num)
  have iD : Integrable D μ := hD.lp.integrable (by norm_num)
  have iT : Integrable T μ := lT.integrable (by norm_num)
  have a1 : ∫ ω, skew θ (W.pos n ω + D ω + ξ) ∂μ =
      ∫ ω, T ω * W.pos n ω ∂μ + ∫ ω, T ω * D ω ∂μ + ξ * ∫ ω, T ω ∂μ := by
    have i1 : Integrable (fun ω => T ω * W.pos n ω + T ω * D ω) μ := (ig iP).add (ig iD)
    rw [← integral_const_mul, ← integral_add (ig iP) (ig iD), ← integral_add i1 (iT.const_mul ξ)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← skew_eq]; simp only [T, Walk.std, S]; ring
  set κ : ℕ → ℝ := fun i => 1 / rat R n i with hκ
  have κm : ∀ i j, i ≤ j → κ i ≤ κ j := fun i j hij => inv_rat h h1 n hij
  have κ0 : ∀ i, 0 < κ i := fun i => one_div_pos.2 (rat_pos h h1 n i).2
  have a2 := Walk.dual_start (W := W) lT hD.lp hD.meas (k := fun i => κ (aft P n i)) (fun i => κ0 _) (κ0 0)
  have a3 := cell_cost hD.zero hD.last hD.le (κ0 0).le κm (w := u ^ 2 / n) (by positivity) hδ
    (v := ∫ ω, D ω ^ 2 ∂μ) (by rw [div_mul_cancel₀ _ n0.ne']; exact hD.tot) hD.err
  set p : ℕ → ℝ := fun j => ∫ ω, Walk.std θ (W.pred S j) ω ^ 2 ∂μ with hp
  have pe : ∀ j, W.power T j = p j := fun j => Walk.std_power hS j
  simp only [pe, hκ, one_div_one_div] at a2 a3
  have pj : ∀ j, p j = c ^ 2 * W.Gam S j - 2 * c * r * ∫ ω, S ω ∂μ + r ^ 2 := fun j => Walk.std_sq hS j
  have pd : ∀ j, p (j + 1) - p j = c ^ 2 * (W.Gam S (j + 1) - W.Gam S j) := fun j => by
    rw [pj, pj]; ring
  have dG : ∀ j, 0 ≤ W.Gam S (j + 1) - W.Gam S j := fun j => sub_nonneg.2 (Walk.Gam_mono hS j.le_succ)
  have a4 : 1 / rat R n n = 1 / R 1 := by rw [rat, node_end hn]
  have a5 : ∀ M, rat R n 0 * p 0 + ∑ i ∈ Finset.range M, rat R n (i + 1) * (p (i + 1) - p i) =
      ∑ i ∈ Finset.range M, (rat R n i - rat R n (i + 1)) * p i + rat R n M * p M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have a6 := a5 n
  have e1 : rat R n n = R 1 := by rw [rat, node_end hn]
  have mean : ∫ ω, T ω ∂μ = c * ∫ ω, S ω ∂μ - r := by
    simp only [T, Walk.std]
    rw [integral_sub (hS.int.const_mul _) (integrable_const _), integral_const_mul]; simp [c, r]
  have pN : p n = 1 - 2 * r * ∫ ω, T ω ∂μ := by
    rw [pj, Walk.Gam_end hS hS.meas, mean]; linear_combination cs
  rw [pN, e1] at a6
  have ld : ∀ i, slope R n i * (mesh n i : ℝ) = rat R n i - rat R n (i + 1) := fun i => by
    rw [mesh_coe]; exact slope_div hn i
  have a8 := Walk.std_le (W := W) (θ := θ) hS (slope_nonneg h.toCone n) y
  set q := ∑ i ∈ Finset.range n, slope R n i * (mesh n i : ℝ) / 2 * p i with hq
  have a9 : ∑ i ∈ Finset.range n, (rat R n i - rat R n (i + 1)) * p i = 2 * q := by
    rw [hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← ld]; ring
  have a10 := mul_le_mul_of_nonneg_left (lower_sum h h1 hn) (sq_nonneg u)
  have a11 : u ^ 2 * (1 / (n : ℝ) * ∑ l ∈ Finset.range n, 1 / rat R n l) =
      u ^ 2 / n * ∑ l ∈ Finset.range n, 1 / rat R n l := by ring
  rw [a11] at a10
  have a12 : ∑ i ∈ Finset.range n, (rat R n (i + 1) - rat R n (aft P n i)) * (p (i + 1) - p i) =
      ∑ i ∈ Finset.range n, rat R n (i + 1) * (p (i + 1) - p i) -
        ∑ i ∈ Finset.range n, rat R n (aft P n i) * (p (i + 1) - p i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have a13 : ∑ i ∈ Finset.range n, (rat R n (i + 1) - rat R n (aft P n i)) *
      (W.Gam S (i + 1) - W.Gam S i) ≤
        ∑ i ∈ Finset.range n, (rat R n (i + 1) - rat R n (aft P n i)) * (p (i + 1) - p i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [pd]
    refine mul_le_mul_of_nonneg_left ?_
      (sub_nonneg.2 (rat_anti h n (aft_spec hD.last (Finset.mem_range.1 hi)).2))
    nlinarith [dG i]
  rw [a4] at a3
  have a14 : δ * (1 / R 1) = δ / R 1 := by ring
  rw [a14] at a3
  refine ⟨S, hS, ∫ ω, T ω * W.pos n ω ∂μ + y * ∫ ω, T ω ∂μ + q + R 1 / 2, by linarith, ?_, ?_⟩
  · -- close to the absolute score of the sign
    have b1 : ∫ ω, T ω * W.pos n ω ∂μ = c * ∫ ω, S ω * W.pos n ω ∂μ := by
      have : ∀ ω, T ω * W.pos n ω = c * (S ω * W.pos n ω) - r * W.pos n ω := fun ω => by
        simp only [T, Walk.std]; ring
      simp only [this]
      rw [integral_sub ((Walk.sign_int hS iP).const_mul _) (iP.const_mul _), integral_const_mul,
        integral_const_mul, pos_mean W le_rfl]; ring
    have b2 := mul_le_mul_of_nonneg_left (sign_pos hn hS) (by linarith : 0 ≤ c - 1)
    have b3 : |∫ ω, T ω ∂μ| ≤ c + |r| := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall bT)
      simpa using this
    have b4 : y * ∫ ω, T ω ∂μ ≤ |y| * (c + |r|) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left b3 (abs_nonneg y)
    have G0 := widen_nonneg θ
    have b6 : ∀ i, p i ≤ W.Gam S i + widen θ := std_widen hS θ
    have b7 : 2 * q ≤ ∑ i ∈ Finset.range n, (rat R n i - rat R n (i + 1)) * W.Gam S i + R 0 * widen θ := by
      rw [← a9]
      have : ∀ i ∈ Finset.range n, (rat R n i - rat R n (i + 1)) * p i ≤
          (rat R n i - rat R n (i + 1)) * W.Gam S i + (rat R n i - rat R n (i + 1)) * widen θ := fun i _ => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (b6 i) (sub_nonneg.2 (rat_anti h n i.le_succ))
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub' (fun i => rat R n i), e1]
      have := mul_le_mul_of_nonneg_right (by linarith [rat_le h n 0] : rat R n 0 - R 1 ≤ R 0) G0
      linarith
    have b8 : W.score R S = ∫ ω, S ω * W.pos n ω ∂μ +
        (∑ i ∈ Finset.range n, (rat R n i - rat R n (i + 1)) * W.Gam S i + R 1) / 2 := rfl
    rw [b8, b1, slack]
    linarith
  · unfold cells total
    rw [a1, hξ]
    rw [Finset.sum_sub_distrib, mul_sub]
    linarith

end walk

end GaussianRounds
