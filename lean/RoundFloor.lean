import RoundLimit
import RoundApart

/-! Every interval has a probability under the law of a feedback path that is bounded below
uniformly over the grids. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {p : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}

lemma heat_borel (e : ℝ≥0) {F : ℝ → ℝ} (hF : Measurable F) : Measurable (heat e F) := by
  have : StronglyMeasurable fun q : ℝ × ℝ => F (q.1 + q.2) :=
    (hF.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  exact (this.integral_prod_right' (ν := gau e)).measurable

lemma heat_unit (e : ℝ≥0) {F : ℝ → ℝ} (hF : Measurable F) (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1)
    (x : ℝ) : 0 ≤ heat e F x ∧ heat e F x ≤ 1 := by
  have m : Mild F := .bdd hF (A := 1) fun x => by rw [abs_of_nonneg (h0 x)]; exact h1 x
  refine ⟨integral_nonneg fun z => h0 _, ?_⟩
  have := heat_mono (d := e) m (Mild.const 1) h1 x
  rwa [heat_const] at this

/-- Square of an average of a product. -/
lemma sq_int_le {ν : Measure ℝ} {f g : ℝ → ℝ} (h1 : Integrable (fun z => f z ^ 2) ν)
    (h2 : Integrable (fun z => g z ^ 2) ν) (h3 : Integrable (fun z => f z * g z) ν) :
    (∫ z, f z * g z ∂ν) ^ 2 ≤ (∫ z, f z ^ 2 ∂ν) * ∫ z, g z ^ 2 ∂ν := by
  set P := ∫ z, f z * g z ∂ν
  set Q := ∫ z, f z ^ 2 ∂ν
  set G := ∫ z, g z ^ 2 ∂ν
  have Q0 : 0 ≤ Q := integral_nonneg fun z => sq_nonneg _
  have key : ∀ s : ℝ, 0 ≤ s ^ 2 * Q - 2 * s * P + G := fun s => by
    have a : 0 ≤ ∫ z, (s * f z - g z) ^ 2 ∂ν := integral_nonneg fun z => sq_nonneg _
    have e : ∀ z, (s * f z - g z) ^ 2 = s ^ 2 * f z ^ 2 - 2 * s * (f z * g z) + g z ^ 2 :=
      fun z => by ring
    simp only [e] at a
    have i : Integrable (fun z => s ^ 2 * f z ^ 2 - 2 * s * (f z * g z)) ν :=
      (h1.const_mul _).sub (h3.const_mul _)
    rwa [integral_add i h2, integral_sub (h1.const_mul _) (h3.const_mul _), integral_const_mul,
      integral_const_mul] at a
  rcases Q0.eq_or_lt with h | h
  · rw [← h, zero_mul]
    have P0 : P = 0 := by
      by_contra hP
      have := key ((G + 1) / (2 * P))
      rw [← h] at this
      have e : 2 * ((G + 1) / (2 * P)) * P = G + 1 := by field_simp
      rw [e] at this; linarith
    rw [P0]; norm_num
  · have := key (P / Q)
    have e : (P / Q) ^ 2 * Q - 2 * (P / Q) * P + G = G - P ^ 2 / Q := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ h] at this
    linarith

/-- Square of an average against the average after a shift. -/
theorem cs_step (e : ℝ≥0) {F : ℝ → ℝ} (hF : Measurable F) (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1)
    (x t : ℝ) : heat e F x ^ 2 ≤ Real.exp (e * t ^ 2) * heat e (fun y => F y ^ 2) (x + e * t) := by
  have a := shift_density e t (F := fun z => F (x + z))
  set w : ℝ → ℝ := fun z => Real.exp (-(t * z) - e * t ^ 2 / 2)
  have mw : Mild w := by
    have := ((lip_abs.short.exp |t|).mul (Mild.const 1))
    refine Mild.of_le (by fun_prop) (abs_nonneg t) (A := 1) fun z => ?_
    rw [abs_of_pos (Real.exp_pos _), one_mul]
    refine Real.exp_le_exp.2 ?_
    have q1 := neg_abs_le (t * z)
    rw [abs_mul] at q1
    have : 0 ≤ (e : ℝ) * t ^ 2 / 2 := by positivity
    linarith
  have mF : Mild fun z => F (x + (z + e * t)) := .bdd (by fun_prop) (A := 1) fun z => by
    rw [abs_of_nonneg (h0 _)]; exact h1 _
  have b := sq_int_le (mF.sq.int e) (mw.sq.int e) ((mF.mul mw).int e)
  have c : ∫ z, w z ^ 2 ∂(gau e) = Real.exp (e * t ^ 2) := by
    have m := mgf_gaussianReal (μ := 0) (v := e) (X := id) (p := gau e) (by simp) (-(2 * t))
    have r : ∀ z, w z ^ 2 = Real.exp (-(e * t ^ 2)) * Real.exp (-(2 * t) * id z) := fun z => by
      simp only [w]
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp only [id]; push_cast; ring
    simp only [r]
    rw [integral_const_mul]
    unfold mgf at m
    rw [m, ← Real.exp_add]; congr 1; ring
  rw [c] at b
  have e1 : ∫ z, F (x + (z + e * t)) * w z ∂(gau e) = heat e F x := a
  have e2 : ∫ z, F (x + (z + e * t)) ^ 2 ∂(gau e) = heat e (fun y => F y ^ 2) (x + e * t) := by
    unfold heat
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; congr 2; ring)
  rw [e1, e2] at b
  linarith

/-- Average of `φ` at the end of `n` steps of the feedback path from `x` at step `k`. -/
def after (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (p : ℕ → ℝ → ℝ) (φ : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | _, 0 => φ
  | k, n + 1 => fun x => heat (d k) (after l d p φ (k + 1) n) (x + l k * d k * p k x)

lemma after_unit (hp : ∀ k, Measurable (p k)) (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∀ x, φ x ≤ 1) (n : ℕ) : ∀ k, Measurable (after l d p φ k n) ∧
      (∀ x, 0 ≤ after l d p φ k n x) ∧ ∀ x, after l d p φ k n x ≤ 1 := by
  induction n with
  | zero => exact fun _ => ⟨hφ, h0, h1⟩
  | succ n ih =>
    intro k
    obtain ⟨a, b, c⟩ := ih (k + 1)
    have := hp k
    refine ⟨(heat_borel (d k) a).comp (by fun_prop), fun x => ?_, fun x => ?_⟩
    · exact (heat_unit (d k) a b c _).1
    · exact (heat_unit (d k) a b c _).2

/-- The law of the feedback path averages the remaining steps. -/
theorem trail_after (hp : ∀ k, Measurable (p k)) (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∀ x, φ x ≤ 1) (n : ℕ) : ∀ k, ∫ x, φ x ∂(trail l d p (k + n)) =
      ∫ x, after l d p φ k n x ∂(trail l d p k) := by
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    rw [show k + (n + 1) = k + 1 + n by ring, ih (k + 1)]
    obtain ⟨a, b, c⟩ := after_unit (l := l) (d := d) hp hφ h0 h1 n (k + 1)
    have := hp k
    have pr := trail_prob (l := l) (d := d) hp k
    have mm : Measurable fun q : ℝ × ℝ => q.1 + l k * d k * p k q.1 + q.2 := by fun_prop
    rw [trail, integral_map mm.aemeasurable a.aestronglyMeasurable, integral_prod]
    · rfl
    · exact Integrable.of_bound (a.comp mm).aestronglyMeasurable 1
        (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (b _)]; exact c _)

/-- **A bounded drift costs a bounded factor.** -/
theorem after_low (hp : ∀ k, Measurable (p k)) (hb : ∀ k x, |p k x| ≤ 1) (hφ : Measurable φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {L : ℝ} (L0 : 0 ≤ L) (n : ℕ) : ∀ k,
      (∀ i, k ≤ i → i < k + n → |l i| ≤ L) → ∀ x,
      heat (∑ i ∈ Finset.Ico k (k + n), d i) φ x ^ 2 ≤
        Real.exp (L ^ 2 * ∑ i ∈ Finset.Ico k (k + n), (d i : ℝ)) * after l d p φ k n x := by
  have mφ : Mild φ := .bdd hφ (A := 1) fun x => by rw [abs_of_nonneg (h0 x)]; exact h1 x
  induction n with
  | zero =>
    intro k _ x
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, one_mul, after]
    have : heat 0 φ x = φ x := by simp [heat, gau, gaussianReal_zero_var]
    rw [this]
    nlinarith [h0 x, h1 x]
  | succ n ih =>
    intro k hk x
    have s1 : ∑ i ∈ Finset.Ico k (k + (n + 1)), d i = d k + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), d i := by
      rw [show k + 1 + n = k + (n + 1) by ring]
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have s2 : ∑ i ∈ Finset.Ico k (k + (n + 1)), (d i : ℝ) =
        d k + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), (d i : ℝ) := by
      rw [show k + 1 + n = k + (n + 1) by ring]
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    rw [s1, s2, ← heat_heat mφ]
    set s := ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), d i
    set s' := ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), (d i : ℝ)
    have u := heat_unit s hφ h0 h1
    obtain ⟨a, b, c⟩ := after_unit (l := l) (d := d) hp hφ h0 h1 n (k + 1)
    have st := cs_step (d k) (heat_borel s hφ) (fun y => (u y).1) (fun y => (u y).2) x (l k * p k x)
    refine st.trans ?_
    have e : x + (d k : ℝ) * (l k * p k x) = x + l k * d k * p k x := by ring
    rw [e]
    have mA : Mild (after l d p φ (k + 1) n) := .bdd a (A := 1) fun x => by
      rw [abs_of_nonneg (b x)]; exact c x
    have m1 : Mild fun y => heat s φ y ^ 2 :=
      (Mild.bdd (heat_borel s hφ) (A := 1) fun x => by rw [abs_of_nonneg (u x).1]; exact (u x).2).sq
    have h2 := heat_mono (d := d k) m1 ((Mild.const (Real.exp (L ^ 2 * s'))).mul mA)
      (ih (k + 1) fun i hi hi' => hk i (by omega) (by omega)) (x + l k * d k * p k x)
    have h3 : heat (d k) (fun y => Real.exp (L ^ 2 * s') * after l d p φ (k + 1) n y)
        (x + l k * d k * p k x) = Real.exp (L ^ 2 * s') * after l d p φ k (n + 1) x := by
      unfold heat; rw [integral_const_mul]; rfl
    rw [h3] at h2
    have h4 : (d k : ℝ) * (l k * p k x) ^ 2 ≤ L ^ 2 * d k := by
      have q1 : |l k * p k x| ≤ L := by
        rw [abs_mul]
        calc _ ≤ L * 1 := mul_le_mul (hk k le_rfl (by omega)) (hb k x) (abs_nonneg _) L0
          _ = L := mul_one L
      have q2 : (l k * p k x) ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) q1 2
      have := mul_le_mul_of_nonneg_left q2 (NNReal.coe_nonneg (d k))
      linarith
    have z0 : 0 ≤ heat (d k) (fun y => heat s φ y ^ 2) (x + l k * d k * p k x) :=
      integral_nonneg fun z => sq_nonneg _
    calc _ ≤ Real.exp (L ^ 2 * d k) * (Real.exp (L ^ 2 * s') * after l d p φ k (n + 1) x) :=
          mul_le_mul (Real.exp_le_exp.2 h4) h2 z0 (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {W : Walk μ N d}
  [IsProbabilityMeasure μ]

/-- Variance of the walk on an event known at the start. -/
theorem pos_weight {ζ : Ω → ℝ} (hm : Measurable[W.G 0] ζ) (h0 : ∀ ω, 0 ≤ ζ ω) (h1 : ∀ ω, ζ ω ≤ 1)
    {k : ℕ} (hk : k ≤ N) : ∫ ω, ζ ω * W.pos k ω ^ 2 ∂μ =
      (∑ i ∈ Finset.range k, (d i : ℝ)) * ∫ ω, ζ ω ∂μ := by
  have mζ : Measurable ζ := hm.mono (W.le 0) le_rfl
  have bζ : ∀ ω, |ζ ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (h0 ω)]; exact h1 ω
  have iζ : Integrable ζ μ := Integrable.of_bound mζ.aestronglyMeasurable 1 (Eventually.of_forall bζ)
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    have hk' : k < N := by omega
    have hX : Measurable[W.G k] fun ω => (ζ ω, W.pos k ω) :=
      (hm.mono (W.mono k.zero_le) le_rfl).prodMk (pos_meas hk'.le)
    have i1 := mul_int mζ bζ (pos_memLp (W := W) hk).integrable_sq
    have a := (fresh (W.le k) hX (g_meas hk') (W.gi k hk') (W.gl k hk')
      (Ψ := fun q : (ℝ × ℝ) × ℝ => q.1.1 * (q.1.2 + q.2) ^ 2) (by fun_prop)
      (i1.congr (Eventually.of_forall fun ω => by
        simp only [pos, Finset.sum_range_succ]))).1
    have e1 : ∫ ω, ζ ω * W.pos (k + 1) ω ^ 2 ∂μ = ∫ ω, ζ ω * (W.pos k ω + W.g k ω) ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => by simp only [pos, Finset.sum_range_succ])
    have v : ∀ s : ℝ, ∫ z, (s + z) ^ 2 ∂(gau (d k)) = s ^ 2 + d k := fun s => by
      have w := variance_fun_id_gaussianReal (μ := 0) (v := d k)
      rw [variance_eq_integral measurable_id'.aemeasurable] at w
      simp only [integral_id_gaussianReal, sub_zero] at w
      have e : ∀ z : ℝ, (s + z) ^ 2 = s ^ 2 + 2 * s * z + z ^ 2 := fun z => by ring
      simp only [e]
      have j1 : Integrable (fun z : ℝ => 2 * s * z) (gau (d k)) := (Mild.id.int _).const_mul _
      have j2 : Integrable (fun z : ℝ => s ^ 2 + 2 * s * z) (gau (d k)) := (integrable_const _).add j1
      rw [integral_add j2 (Mild.id.sq.int _), integral_add (integrable_const _) j1,
        integral_const_mul, integral_id_gaussianReal, w]
      simp
    have e2 : ∀ ω, ∫ z, ζ ω * (W.pos k ω + z) ^ 2 ∂(gau (d k)) =
        ζ ω * W.pos k ω ^ 2 + d k * ζ ω := fun ω => by rw [integral_const_mul, v]; ring
    rw [e1, show ∫ ω, ζ ω * (W.pos k ω + W.g k ω) ^ 2 ∂μ = _ from a]
    simp only [e2]
    rw [integral_add (mul_int mζ bζ (pos_memLp (W := W) hk'.le).integrable_sq) (iζ.const_mul _),
      ih (by omega), integral_const_mul, Finset.sum_range_succ]
    ring

/-- A path that is in place shortly before the end stays in place with probability one half. -/
theorem feed_stay (hl : ∀ k, 0 ≤ l k) (hp : ∀ k, Measurable (p k)) (hb : ∀ k x, |p k x| ≤ 1)
    {J : ℕ} (hJ : J ≤ N) {m h : ℝ} (hh : 0 < h)
    (hD : ∑ i ∈ Finset.range (N - J), l (J + i) * d (J + i) ≤ h / 3)
    (hV : ∑ i ∈ Finset.range (N - J), (d (J + i) : ℝ) ≤ h ^ 2 / 18) :
    μ.real {ω | |W.feed l p J ω - m| ≤ h / 3} / 2 ≤ μ.real {ω | |W.feed l p N ω - m| ≤ h} := by
  set A := {ω | |W.feed l p J ω - m| ≤ h / 3}
  set B := {ω | |W.feed l p N ω - m| ≤ h}
  have mJ := feed_meas (W := W) (l := l) hp hJ
  have mN := (feed_meas (W := W) (l := l) hp le_rfl).mono (W.le N) le_rfl
  have mA' : MeasurableSet[W.G J] A := mJ (ball_set m (h / 3))
  have mA : MeasurableSet A := W.le J _ mA'
  have mB : MeasurableSet B := mN (ball_set m h)
  set ζ : Ω → ℝ := A.indicator fun _ => 1
  have mζ : Measurable[W.G J] ζ := (@measurable_const _ _ _ (W.G J) _).indicator mA'
  have ζ0 : ∀ ω, 0 ≤ ζ ω := fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω
  have ζ1 : ∀ ω, ζ ω ≤ 1 := fun ω => indicator_le_self' (fun _ _ => zero_le_one) ω
  have iζ : ∫ ω, ζ ω ∂μ = μ.real A := integral_indicator_one mA
  have w := pos_weight (W := W.drop J) (k := N - J) (ζ := ζ) mζ ζ0 ζ1 le_rfl
  rw [iζ] at w
  set Z : Ω → ℝ := (W.drop J).pos (N - J)
  have mZ : MemLp Z 2 μ := pos_memLp (W := W.drop J) le_rfl
  have step : ∀ n, J + n ≤ N → ∀ ω, |W.feed l p (J + n) ω - W.feed l p J ω - (W.drop J).pos n ω| ≤
      ∑ i ∈ Finset.range n, l (J + i) * d (J + i) := by
    intro n
    induction n with
    | zero => intro _ ω; simp [pos]
    | succ n ih =>
      intro hn ω
      have e : W.feed l p (J + (n + 1)) ω - W.feed l p J ω - (W.drop J).pos (n + 1) ω =
          (W.feed l p (J + n) ω - W.feed l p J ω - (W.drop J).pos n ω) +
            l (J + n) * d (J + n) * p (J + n) (W.feed l p (J + n) ω) := by
        have e1 : W.feed l p (J + (n + 1)) ω = W.feed l p (J + n) ω +
          l (J + n) * d (J + n) * p (J + n) (W.feed l p (J + n) ω) + W.g (J + n) ω := rfl
        have e2 : (W.drop J).pos (n + 1) ω = (W.drop J).pos n ω + W.g (J + n) ω :=
          Finset.sum_range_succ _ _
        rw [e1, e2]; ring
      rw [e, Finset.sum_range_succ]
      refine (abs_add_le _ _).trans (add_le_add (ih (by omega) ω) ?_)
      have q : 0 ≤ l (J + n) * (d (J + n) : ℝ) := mul_nonneg (hl _) (NNReal.coe_nonneg _)
      rw [abs_mul, abs_of_nonneg q]
      exact mul_le_of_le_one_right q (hb _ _)
  have near : ∀ ω, |W.feed l p N ω - W.feed l p J ω - Z ω| ≤ h / 3 := fun ω => by
    have := step (N - J) (by omega) ω
    rw [show J + (N - J) = N by omega] at this
    exact this.trans hD
  -- pointwise bound
  have pt : ∀ ω, ζ ω - 9 / h ^ 2 * (ζ ω * Z ω ^ 2) ≤ B.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    have b0 : 0 ≤ B.indicator (fun _ => (1 : ℝ)) ω := indicator_nonneg (fun _ _ => zero_le_one) ω
    by_cases hA : ω ∈ A
    · have e : ζ ω = 1 := indicator_of_mem hA _
      rw [e, one_mul]
      by_cases hB : ω ∈ B
      · rw [indicator_of_mem hB]
        have : 0 ≤ 9 / h ^ 2 * Z ω ^ 2 := by positivity
        linarith
      · rw [indicator_of_notMem hB]
        have c1 : |W.feed l p J ω - m| ≤ h / 3 := hA
        have c2 : h < |W.feed l p N ω - m| := not_le.1 hB
        have c3 := near ω
        have c4 : |W.feed l p N ω - m| ≤ |W.feed l p N ω - W.feed l p J ω - Z ω| +
            |W.feed l p J ω - m| + |Z ω| := by
          have : W.feed l p N ω - m = (W.feed l p N ω - W.feed l p J ω - Z ω) +
            (W.feed l p J ω - m) + Z ω := by ring
          rw [this]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have c5 : h / 3 ≤ |Z ω| := by linarith
        have c6 : (h / 3) ^ 2 ≤ Z ω ^ 2 := by
          rw [← sq_abs (Z ω)]; exact pow_le_pow_left₀ (by positivity) c5 2
        have c7 : 1 ≤ 9 / h ^ 2 * Z ω ^ 2 := by
          have : 9 / h ^ 2 * (h / 3) ^ 2 = 1 := by field_simp; norm_num
          rw [← this]
          exact mul_le_mul_of_nonneg_left c6 (by positivity)
        linarith
    · have e : ζ ω = 0 := indicator_of_notMem hA _
      rw [e]; simpa using b0
  have mζ' : Measurable ζ := mζ.mono (W.le J) le_rfl
  have bζ : ∀ ω, |ζ ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (ζ0 ω)]; exact ζ1 ω
  have i1 : Integrable ζ μ := Integrable.of_bound mζ'.aestronglyMeasurable 1 (Eventually.of_forall bζ)
  have i2 : Integrable (fun ω => ζ ω * Z ω ^ 2) μ := mul_int mζ' bζ mZ.integrable_sq
  have i3 : Integrable (fun ω => ζ ω - 9 / h ^ 2 * (ζ ω * Z ω ^ 2)) μ := i1.sub (i2.const_mul _)
  have fin := integral_mono i3 ((integrable_const (1 : ℝ)).indicator mB) pt
  have e3 : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real B := integral_indicator_one mB
  have e4 : ∫ ω, (ζ ω - 9 / h ^ 2 * (ζ ω * Z ω ^ 2)) ∂μ = μ.real A -
      9 / h ^ 2 * ((∑ i ∈ Finset.range (N - J), (d (J + i) : ℝ)) * μ.real A) := by
    rw [← w, ← iζ, ← integral_const_mul]
    exact integral_sub i1 (i2.const_mul _)
  rw [e3, e4] at fin
  have a0 : 0 ≤ μ.real A := measureReal_nonneg
  have e5 : 9 / h ^ 2 * ((∑ i ∈ Finset.range (N - J), (d (J + i) : ℝ)) * μ.real A) ≤ μ.real A / 2 := by
    calc _ ≤ 9 / h ^ 2 * (h ^ 2 / 18 * μ.real A) := by gcongr
      _ = _ := by field_simp; ring
  linarith

end Walk

/-- Slopes up to a time before one. -/
lemma slope_early {β : ℝ → ℝ} (h : Cone β) {N k : ℕ} (hk : k < N) {t : ℝ} (ht : t < 1)
    (hkt : ((k : ℝ) + 1) / N ≤ t) : slope β N k ≤ β 0 / (1 - t) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e1 : node N k = k / N := node_of_le (by omega)
  have e2 : node N (k + 1) = (k + 1) / N := by rw [node_of_le (by omega)]; push_cast; ring
  have m1 := node_mem N k
  have m2 := node_mem N (k + 1)
  have a := h.conc.slope_anti_adjacent m1 (right_mem_Icc.2 zero_le_one) (y := node N (k + 1))
    (by rw [e1, e2]; gcongr; linarith) (by rw [e2]; linarith)
  have d1 : node N (k + 1) - node N k = 1 / N := by rw [e1, e2]; ring
  have d2 : 1 - t ≤ 1 - node N (k + 1) := by rw [e2]; linarith
  rw [d1, div_div_eq_mul_div, div_one] at a
  have e3 : slope β N k = -((β (node N (k + 1)) - β (node N k)) * N) := by rw [slope]; ring
  have e4 := h.le_zero m2
  have e5 := h.last
  have t0 : 0 < 1 - t := by linarith
  have b : -((β 1 - β (node N (k + 1))) / (1 - node N (k + 1))) ≤ β 0 / (1 - t) := by
    rw [← neg_div]
    exact div_le_div₀ (h.nonneg (left_mem_Icc.2 zero_le_one)) (by linarith) t0 d2
  rw [e3]; linarith

/-- Gaussian laws of variance between one half and one charge an interval. -/
lemma gauss_floor (m : ℝ) {r : ℝ} (hr : 0 < r) : ∃ c > 0, ∀ s : ℝ≥0, 1 / 2 ≤ (s : ℝ) → (s : ℝ) ≤ 1 →
    c ≤ heat s (({x | |x - m| ≤ r} : Set ℝ).indicator fun _ => 1) 0 := by
  set k0 := |m| + r
  refine ⟨2 * r * ((√(2 * Real.pi))⁻¹ * Real.exp (-k0 ^ 2)), by positivity, fun s s1 s2 => ?_⟩
  have s0 : (0 : ℝ) < s := by linarith
  have sne : s ≠ 0 := fun hs => by rw [hs] at s0; exact lt_irrefl _ s0
  have pdf : (√(2 * Real.pi))⁻¹ * Real.exp (-k0 ^ 2) ≤ gaussianPDFReal 0 s k0 := by
    unfold gaussianPDFReal
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
    · refine inv_anti₀ (by positivity) (Real.sqrt_le_sqrt ?_)
      have := Real.pi_pos
      nlinarith
    · refine Real.exp_le_exp.2 ?_
      rw [sub_zero, neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg k0]
  have hh := heat_low sne (φ := ({x | |x - m| ≤ r} : Set ℝ).indicator fun _ => 1)
    (measurable_const.indicator (ball_set m r))
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
    (a := m - r) (b := m + r) (K := k0) (x := 0)
    (by linarith) (by have := neg_abs_le m; simp only [k0]; linarith)
    (by have := le_abs_self m; simp only [k0]; linarith) fun y hy => by
      have q : |y - m| ≤ r := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have : y ∈ {x : ℝ | |x - m| ≤ r} := q
      exact indicator_of_mem this _
  refine le_trans ?_ hh
  rw [show m + r - (m - r) = 2 * r by ring]
  exact mul_le_mul_of_nonneg_left pdf (by positivity)

/-- Probability of an interval before the drift becomes large. -/
lemma trail_place (hp : ∀ k, Measurable (p k)) (hb : ∀ k x, |p k x| ≤ 1) {L c m r : ℝ}
    (L0 : 0 ≤ L) (c0 : 0 ≤ c) {J : ℕ} (sl : ∀ i < J, |l i| ≤ L) {s : ℝ≥0}
    (hs : s = ∑ i ∈ Finset.range J, d i) (s1 : (s : ℝ) ≤ 1)
    (hc : c ≤ heat s (({x | |x - m| ≤ r} : Set ℝ).indicator fun _ => 1) 0) :
    c ^ 2 * Real.exp (-L ^ 2) ≤ (trail l d p J).real {x | |x - m| ≤ r} := by
  set φ : ℝ → ℝ := ({x | |x - m| ≤ r} : Set ℝ).indicator fun _ => 1
  have mφ : Measurable φ := measurable_const.indicator (ball_set m r)
  have φ0 : ∀ x, 0 ≤ φ x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have φ1 : ∀ x, φ x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le_one) x
  have low := after_low (l := l) (d := d) hp hb mφ φ0 φ1 L0 J 0
    (fun i _ hi => sl i (by omega)) 0
  have tr := trail_after (l := l) (d := d) hp mφ φ0 φ1 J 0
  have t0 : trail l d p 0 = Measure.dirac 0 := rfl
  have iφ : ∫ x, φ x ∂(trail l d p J) = (trail l d p J).real {x | |x - m| ≤ r} :=
    integral_indicator_one (ball_set m r)
  rw [zero_add, t0, integral_dirac, iφ] at tr
  have e : ∑ i ∈ Finset.Ico 0 (0 + J), (d i : ℝ) = s := by
    rw [hs, zero_add, ← Finset.range_eq_Ico]; push_cast; rfl
  rw [← tr, e, zero_add, ← Finset.range_eq_Ico, ← hs] at low
  set P := (trail l d p J).real {x | |x - m| ≤ r}
  have P0 : 0 ≤ P := measureReal_nonneg
  have g2 := (pow_le_pow_left₀ c0 hc 2).trans low
  have q : Real.exp (L ^ 2 * s) ≤ Real.exp (L ^ 2) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right (sq_nonneg _) s1)
  have q2 := g2.trans (mul_le_mul_of_nonneg_right q P0)
  calc _ ≤ Real.exp (L ^ 2) * P * Real.exp (-L ^ 2) := by gcongr
    _ = P := by rw [mul_right_comm, ← Real.exp_add]; simp

/-- The path stays in place at the end, for its law. -/
lemma trail_stay (hl : ∀ k, 0 ≤ l k) (hp : ∀ k, Measurable (p k)) (hb : ∀ k x, |p k x| ≤ 1)
    {J N : ℕ} (hJ : J ≤ N) {m h : ℝ} (hh : 0 < h)
    (hD : ∑ i ∈ Finset.range (N - J), l (J + i) * d (J + i) ≤ h / 3)
    (hV : ∑ i ∈ Finset.range (N - J), (d (J + i) : ℝ) ≤ h ^ 2 / 18) :
    (trail l d p J).real {x | |x - m| ≤ h / 3} / 2 ≤ (trail l d p N).real {x | |x - m| ≤ h} := by
  set W := canon N d
  have st := Walk.feed_stay (W := W) (l := l) hl hp hb hJ (m := m) hh hD hV
  have law : ∀ {j : ℕ}, j ≤ N → ∀ ρ : ℝ, (space N d).real {ω | |W.feed l p j ω - m| ≤ ρ} =
      (trail l d p j).real {x | |x - m| ≤ ρ} := fun {j} hj ρ => by
    rw [← Walk.feed_map (W := W) hp hj, measureReal_def, measureReal_def,
      Measure.map_apply ((Walk.feed_meas hp hj).mono (W.le j) le_rfl) (ball_set m ρ)]
    rfl
  rwa [law hJ, law le_rfl] at st

/-- Drift of the grid after a late step. -/
lemma late_drift {β : ℝ → ℝ} (h : Cone β) {K M J : ℕ} (K0 : 0 < K) (M0 : 0 < M) (hJ : J ≤ K * M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : t ≤ node (K * M) J) :
    ∑ i ∈ Finset.range (K * M - J), slope β K ((J + i) / M) * (mesh (K * M) (J + i) : ℝ) ≤
      β t - β 1 := by
  set N := K * M
  have q : ∀ i ∈ Finset.range (N - J), slope β K ((J + i) / M) * ((mesh N (J + i) : ℝ≥0) : ℝ) =
      chord β K (node N (J + i)) - chord β K (node N (J + (i + 1))) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have := chord_step (β := β) K0 M0 (j := J + i) (by omega)
    rw [mesh_coe, ← add_assoc]; exact this.symm
  rw [Finset.sum_congr rfl q, Finset.sum_range_sub' (fun i => chord β K (node N (J + i)))]
  simp only [add_zero]
  rw [show J + (N - J) = N by omega]
  have q1 := (chord_le h K0 (node_mem N J)).1
  have q2 := (chord_le h K0 (node_mem N N)).2
  have q3 := h.anti ht (node_mem N J) h1
  have q4 := h.anti (node_mem K (⌊node N N * K⌋₊ + 1)) (right_mem_Icc.2 zero_le_one)
    (node_mem K (⌊node N N * K⌋₊ + 1)).2
  linarith

/-- Slopes of a coarse grid at the fine steps before a time are bounded. -/
lemma early_slopes {β : ℝ → ℝ} (h : Cone β) {K M J : ℕ} (K0 : 0 < K) (M0 : 0 < M)
    (hJ : J ≤ K * M) {τ : ℝ} (τ0 : 0 < τ) (Kτ : 4 < K * τ)
    (J2 : (J : ℝ) ≤ K * M - τ * (K * M) + 1) {i : ℕ} (hi : i < J) :
    |slope β K (i / M)| ≤ β 0 / (τ / 2) := by
  have K' : (0 : ℝ) < K := by exact_mod_cast K0
  have M' : (0 : ℝ) < M := by exact_mod_cast M0
  rw [abs_of_nonneg (slope_nonneg h K _)]
  have j1 : i / M < K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  have e : β 0 / (τ / 2) = β 0 / (1 - (1 - τ / 2)) := by congr 1; ring
  rw [e]
  refine slope_early h j1 (by linarith) ?_
  have i2 : ((i / M : ℕ) : ℝ) ≤ i / M := Nat.cast_div_le
  have i3 : (i : ℝ) ≤ J := by exact_mod_cast hi.le
  have i5 : (i : ℝ) / M ≤ K - τ * K + 1 := by
    rw [div_le_iff₀ M']
    have : (1 : ℝ) ≤ M := by exact_mod_cast M0
    nlinarith
  rw [div_le_iff₀ K']
  nlinarith

/-- **Every interval has a probability bounded below**, uniformly over the fine grids and over all
feedbacks bounded by one. -/
theorem trail_floor {β : ℝ → ℝ} (h : Cone β) (m : ℝ) {r : ℝ} (hr : 0 < r) : ∃ a > 0, ∃ K₀ : ℕ,
    ∀ K ≥ K₀, 0 < K → ∀ M > 0, ∀ p : ℕ → ℝ → ℝ, (∀ k, Measurable (p k)) → (∀ k x, |p k x| ≤ 1) →
      a ≤ (trail (fun j => slope β K (j / M)) (mesh (K * M)) p (K * M)).real {x | |x - m| ≤ r} := by
  have b0 := h.nonneg (left_mem_Icc.2 (zero_le_one (α := ℝ)))
  obtain ⟨τ, τ0, τ1, τ2, τ3⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ τ ≤ r ^ 2 / 18 ∧ β (1 - τ) ≤ β 1 + r / 3 := by
    have c := h.cont 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨δ, δ0, hδ⟩ := Metric.continuousWithinAt_iff.1 c (r / 3) (by positivity)
    refine ⟨min (δ / 2) (min (1 / 2) (r ^ 2 / 18)), by positivity,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _), ?_⟩
    set τ := min (δ / 2) (min (1 / 2) (r ^ 2 / 18))
    have t0 : 0 < τ := by positivity
    have t1 : τ ≤ δ / 2 := min_le_left _ _
    have t2 : τ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have q := hδ (x := 1 - τ) ⟨by linarith, by linarith⟩ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at q
    linarith [(abs_lt.1 q).2]
  obtain ⟨c, c0, hc⟩ := gauss_floor m (r := r / 3) (by positivity)
  set L := β 0 / (τ / 2)
  have L0 : 0 ≤ L := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 / τ)
  refine ⟨c ^ 2 * Real.exp (-L ^ 2) / 2, by positivity, K₀, fun K hK K0 M M0 p hp hb => ?_⟩
  have N0 : 0 < K * M := Nat.mul_pos K0 M0
  have N' : (0 : ℝ) < (K * M : ℕ) := by exact_mod_cast N0
  have NKM : ((K * M : ℕ) : ℝ) = K * M := by push_cast; rfl
  have Kτ : 4 < K * τ := by
    rw [div_lt_iff₀ τ0] at hK₀
    exact hK₀.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) τ0.le)
  obtain ⟨J, J1, J2, J3⟩ : ∃ J : ℕ, J ≤ K * M ∧ ((K * M : ℕ) : ℝ) - τ * (K * M : ℕ) ≤ J ∧
      (J : ℝ) ≤ (K * M : ℕ) - τ * (K * M : ℕ) + 1 := by
    refine ⟨⌈((K * M : ℕ) : ℝ) - τ * (K * M : ℕ)⌉₊, Nat.ceil_le.2 (by nlinarith), Nat.le_ceil _,
      (Nat.ceil_lt_add_one (by nlinarith)).le⟩
  have node1 : 1 - τ ≤ node (K * M) J := by
    rw [node_of_le J1, le_div_iff₀ N']; linarith
  have s1 : ((∑ i ∈ Finset.range J, mesh (K * M) i : ℝ≥0) : ℝ) = node (K * M) J := by
    rw [node_of_le J1, NNReal.coe_sum]
    simp only [mesh_coe, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have s2 := (node_mem (K * M) J).2
  have place := trail_place (l := fun j => slope β K (j / M)) (d := mesh (K * M)) hp hb L0 c0.le
    (fun i hi => early_slopes h K0 M0 J1 τ0 Kτ (by rw [← NKM]; exact J3) hi) rfl
    (by rw [s1]; exact s2) (hc _ (by rw [s1]; linarith) (by rw [s1]; exact s2))
  have stay := trail_stay (l := fun j => slope β K (j / M)) (d := mesh (K * M))
    (fun j => slope_nonneg h K _) hp hb J1 (m := m) hr
    (by
      have := late_drift h K0 M0 J1 (t := 1 - τ) ⟨by linarith, by linarith⟩ node1
      linarith)
    (by
      simp only [mesh_coe, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_one_div, div_le_iff₀ N', Nat.cast_sub J1]
      nlinarith)
  exact (div_le_div_of_nonneg_right place zero_le_two).trans stay

end GaussianRounds

#print axioms GaussianRounds.after_low
#print axioms GaussianRounds.trail_after
#print axioms GaussianRounds.trail_floor
