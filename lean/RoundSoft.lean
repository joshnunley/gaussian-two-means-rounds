import RoundFlow
import RoundReach
import RoundMerge

/-! Gaussian averages of smooth positive functions whose derivatives are bounded by the function
itself, with their derivatives in position and in time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {f f1 f2 : ℝ → ℝ}

/-- A function with a derivative of exponential growth is locally Lipschitz in the same way. -/
lemma tame_of (m : Mild f) (m1 : Mild f1) (d1 : ∀ x, HasDerivAt f (f1 x) x) : Tame f f1 := by
  refine ⟨m, m1, fun y _ => d1 y, ?_⟩
  obtain ⟨_, A, c, hc, hA⟩ := m1
  have hA0 := Mild.nonneg hA
  refine ⟨A, c, hA0, hc, fun x y => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := f) (f' := f1)
    (s := uIcc x y) (x := y) (y := x) (C := A * Real.exp (c * (|x| + |y|)))
    (fun z _ => (d1 z).hasDerivWithinAt) (fun z hz => by
      rw [Real.norm_eq_abs]
      refine (hA z).trans ?_
      have : |z| ≤ |x| + |y| := by
        rcases mem_uIcc.1 hz with h | h
        · rw [abs_le]; constructor
          · linarith [neg_abs_le x, abs_nonneg y]
          · linarith [le_abs_self y, abs_nonneg x]
        · rw [abs_le]; constructor
          · linarith [neg_abs_le y, abs_nonneg x]
          · linarith [le_abs_self x, abs_nonneg y]
      gcongr) (convex_uIcc x y) right_mem_uIcc left_mem_uIcc
  simpa [Real.norm_eq_abs] using h

/-- Gaussian integration by parts. -/
lemma stein (m : Mild f) (m1 : Mild f1) (d1 : ∀ x, HasDerivAt f (f1 x) x) :
    ∫ z, f z * z ∂(gau 1) = ∫ z, f1 z ∂(gau 1) := by
  have a := heat_deriv one_ne_zero m 0
  have b := heat_deriv_in one_ne_zero (tame_of m m1 d1) 0
  have := a.unique b
  simpa [heat] using this

/-- Derivative of a Gaussian average in the variance. -/
theorem heat_time (m : Mild f) (m1 : Mild f1) (m2 : Mild f2) (d1 : ∀ x, HasDerivAt f (f1 x) x)
    (d2 : ∀ x, HasDerivAt f1 (f2 x) x) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t : ℝ => heat t.toNNReal f x) (1 / 2 * heat t.toNNReal f2 x) t := by
  have st : 0 < √t := Real.sqrt_pos.2 ht
  have e : (fun t : ℝ => heat t.toNNReal f x) =ᶠ[𝓝 t] fun t => ∫ z, f (x + √t * z) ∂(gau 1) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [heat_scale _ m.1, Real.coe_toNNReal _ hs.le]
  obtain ⟨_, A, c, hc, hA⟩ := m1.shift x
  have hA0 := Mild.nonneg hA
  set r := √(2 * t)
  set q := √(t / 2)
  have q0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gau 1) (x₀ := t)
    (s := Metric.ball t (t / 2)) (F := fun s z => f (x + √s * z))
    (F' := fun s z => f1 (x + √s * z) * (1 / (2 * √s) * z))
    (bound := fun z => A * (1 / (2 * q)) * Real.exp ((c * r + 1) * |z|))
    (Metric.ball_mem_nhds _ (by linarith))
    (Eventually.of_forall fun s => (m.scale x (√s)).1.aestronglyMeasurable)
    ((m.scale x (√t)).int 1)
    (((m1.scale x (√t)).1.mul (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun z s hs => ?_)
    ((int_exp_abs 1 _).const_mul _) (Eventually.of_forall fun z s hs => ?_)
  · refine (key.2.congr_of_eventuallyEq e).congr_deriv ?_
    have s1 : Mild fun z => f1 (x + √t * z) := m1.scale x (√t)
    have s2 : Mild fun z => √t * f2 (x + √t * z) := (Mild.const _).mul (m2.scale x (√t))
    have h1 := stein s1 s2 fun z => by
      have h2 : HasDerivAt (fun z => x + √t * z) (√t) z := by
        simpa using ((hasDerivAt_id z).const_mul (√t)).const_add x
      have := (d2 (x + √t * z)).comp z h2
      rwa [mul_comm] at this
    rw [heat_scale _ m2.1, Real.coe_toNNReal _ ht.le]
    rw [integral_const_mul] at h1
    have e2 : ∀ z, f1 (x + √t * z) * (1 / (2 * √t) * z) =
        1 / (2 * √t) * (f1 (x + √t * z) * z) := fun z => by ring
    simp only [e2]
    rw [integral_const_mul, h1]
    field_simp
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs1 : √s ≤ r := Real.sqrt_le_sqrt (by linarith)
    have hs2 : q ≤ √s := Real.sqrt_le_sqrt (by linarith)
    have sp : 0 < √s := q0.trans_le hs2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * √s))]
    have a1 : |f1 (x + √s * z)| ≤ A * Real.exp (c * r * |z|) := by
      refine (hA _).trans ?_
      rw [abs_mul, abs_of_pos sp, mul_assoc c]
      gcongr
    have a2 : 1 / (2 * √s) * |z| ≤ 1 / (2 * q) * Real.exp |z| :=
      mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith))
        (by linarith [Real.add_one_le_exp |z|]) (abs_nonneg _) (by positivity)
    calc _ ≤ A * Real.exp (c * r * |z|) * (1 / (2 * q) * Real.exp |z|) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have s0 : 0 < s := by linarith
    have h1 : HasDerivAt (fun s => x + √s * z) (1 / (2 * √s) * z) s :=
      ((Real.hasDerivAt_sqrt s0.ne').mul_const z).const_add x
    exact (d1 _).comp s h1

/-- Joint continuity of a Gaussian average in the variance and the position. -/
theorem heat_joint (m : Mild f) (hf : Continuous f) :
    Continuous fun p : ℝ × ℝ => heat p.1.toNNReal f p.2 := by
  have e : (fun p : ℝ × ℝ => heat p.1.toNNReal f p.2) =
      fun p => ∫ z, f (p.2 + √(p.1.toNNReal : ℝ) * z) ∂(gau 1) :=
    funext fun p => heat_scale _ m.1 _
  rw [e, continuous_iff_continuousAt]
  intro p
  obtain ⟨_, A, c, hc, hA⟩ := id m
  have hA0 := Mild.nonneg hA
  have cr : Continuous fun q : ℝ × ℝ => √(q.1.toNNReal : ℝ) :=
    Real.continuous_sqrt.comp (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_fst))
  set r := √(p.1.toNNReal : ℝ) + 1
  have r0 : 0 ≤ r := by positivity
  refine continuousAt_of_dominated (bound := fun z => A * Real.exp (c * (|p.2| + 1)) *
    Real.exp (c * r * |z|)) (Eventually.of_forall fun q => (m.scale _ _).1.aestronglyMeasurable) ?_
    ((int_exp_abs 1 _).const_mul _) (Eventually.of_forall fun z => ?_)
  · have n1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, √(q.1.toNNReal : ℝ) < r :=
      cr.continuousAt.eventually (gt_mem_nhds (by simp [r]))
    have n2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2| < |p.2| + 1 :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [n1, n2] with q h1 h2
    refine Eventually.of_forall fun z => (hA _).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0
    have : |q.2 + √(q.1.toNNReal : ℝ) * z| ≤ |p.2| + 1 + r * |z| := by
      refine (abs_add_le _ _).trans (add_le_add h2.le ?_)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
    calc _ ≤ c * (|p.2| + 1 + r * |z|) := mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  · exact (hf.comp (continuous_snd.add (cr.mul continuous_const))).continuousAt

/-- An even positive function with all derivatives, each bounded by a multiple of the function. -/
structure Jet (p : ℕ → ℝ → ℝ) : Prop where
  der : ∀ j x, HasDerivAt (p j) (p (j + 1) x) x
  pos : ∀ x, 0 < p 0 x
  mild : Mild (p 0)
  bdd : ∀ j, ∃ C, 0 ≤ C ∧ ∀ x, |p j x| ≤ C * p 0 x
  even : ∀ x, p 0 (-x) = p 0 x

section jet
variable {p : ℕ → ℝ → ℝ}

lemma Jet.cont (h : Jet p) (j : ℕ) : Continuous (p j) :=
  continuous_iff_continuousAt.2 fun x => (h.der j x).continuousAt

lemma Jet.milds (h : Jet p) (j : ℕ) : Mild (p j) := by
  obtain ⟨C, hC, hb⟩ := h.bdd j
  obtain ⟨_, A, c, hc, hA⟩ := h.mild
  refine ⟨(h.cont j).measurable, C * A, c, hc, fun x => (hb x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hA x)) hC

lemma Jet.par (h : Jet p) (j : ℕ) (x : ℝ) : p j (-x) = (-1) ^ j * p j x := by
  induction j generalizing x with
  | zero => simpa using h.even x
  | succ j ih =>
    have h1 : HasDerivAt (fun x => p j (-x)) (-p (j + 1) (-x)) x := by
      have := (h.der j (-x)).comp x (hasDerivAt_neg x)
      rwa [mul_neg_one] at this
    have h2 : HasDerivAt (fun x => p j (-x)) ((-1) ^ j * p (j + 1) x) x := by
      rw [funext ih]; exact (h.der j x).const_mul _
    have := h1.unique h2
    rw [pow_succ]; linarith

lemma heat_neg (d : ℝ≥0) (F : ℝ → ℝ) (x : ℝ) : heat d F (-x) = heat d (fun y => F (-y)) x := by
  have h1 : (gau d).map (fun z => -z) = gau d := by simp [gau, gaussianReal_map_neg]
  have h2 : ∫ z, F (-x + z) ∂((gau d).map fun z => -z) = ∫ z, F (-x + -z) ∂(gau d) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := gau d) (fun z => F (-x + z))
  rw [h1] at h2
  rw [heat, heat, h2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only; congr 1; ring

lemma heat_pos (h : Jet p) (d : ℝ≥0) (x : ℝ) : 0 < heat d (p 0) x := by
  have : ∫ z, Real.exp (Real.log (p 0 (x + z))) ∂(gau d) = heat d (p 0) x :=
    integral_congr_ae (Eventually.of_forall fun z => Real.exp_log (h.pos _))
  rw [← this]
  refine integral_exp_pos ((h.mild.int_shift d x).congr (Eventually.of_forall fun z => ?_))
  exact (Real.exp_log (h.pos _)).symm

lemma Jet.heat_bdd (h : Jet p) {j : ℕ} {C : ℝ} (hC : ∀ x, |p j x| ≤ C * p 0 x) (d : ℝ≥0) (x : ℝ) :
    |heat d (p j) x| ≤ C * heat d (p 0) x := by
  rw [abs_le]
  constructor
  · rw [← neg_mul, ← heat_smul]
    exact heat_mono ((Mild.const _).mul h.mild) (h.milds j) (fun y => by
      have := (abs_le.1 (hC y)).1; linarith) x
  · rw [← heat_smul]
    exact heat_mono (h.milds j) ((Mild.const _).mul h.mild) (fun y => (abs_le.1 (hC y)).2) x

lemma Jet.heat (h : Jet p) (d : ℝ≥0) : Jet fun j => heat d (p j) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa only [heat_none] using h
  refine ⟨fun j x => heat_deriv_in hd (tame_of (h.milds j) (h.milds (j + 1)) (h.der j)) x,
    heat_pos h d, ?_, fun j => ?_, fun x => ?_⟩
  · obtain ⟨_, A, c, hc, hA⟩ := id h.mild
    have hA0 := Mild.nonneg hA
    refine ⟨(heat_cont hd h.mild).measurable, A * ∫ z, Real.exp (c * |z|) ∂(gau d), c, hc,
      fun x => ?_⟩
    rw [abs_of_pos (heat_pos h d x), mul_right_comm, ← integral_const_mul]
    refine integral_mono (h.mild.int_shift d x) ((int_exp_abs d c).const_mul _) fun z => ?_
    refine (le_abs_self _).trans ((hA _).trans ?_)
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hc
  · obtain ⟨C, hC, hb⟩ := h.bdd j
    exact ⟨C, hC, h.heat_bdd hb d⟩
  · rw [heat_neg]; congr 1; ext y; exact h.even y

/-- Functions with `n` bounded derivatives. -/
def Soft : ℕ → (ℝ → ℝ) → Prop
  | 0, g => ∃ C, ∀ x, |g x| ≤ C
  | n + 1, g => (∃ C, ∀ x, |g x| ≤ C) ∧ ∃ g', (∀ x, HasDerivAt g (g' x) x) ∧ Soft n g'

variable {g h : ℝ → ℝ}

lemma Soft.bdd {n : ℕ} (hg : Soft n g) : ∃ C, ∀ x, |g x| ≤ C := by
  cases n with
  | zero => exact hg
  | succ n => exact hg.1

lemma Soft.down : ∀ {n : ℕ} {g : ℝ → ℝ}, Soft (n + 1) g → Soft n g
  | 0, _, hg => hg.1
  | _ + 1, _, ⟨hb, g', d, hg'⟩ => ⟨hb, g', d, hg'.down⟩

lemma Soft.const (a : ℝ) : ∀ n, Soft n fun _ => a
  | 0 => ⟨|a|, fun _ => le_rfl⟩
  | n + 1 => ⟨⟨|a|, fun _ => le_rfl⟩, fun _ => 0, fun x => hasDerivAt_const x a, Soft.const 0 n⟩

lemma Soft.add : ∀ {n : ℕ} {g h : ℝ → ℝ}, Soft n g → Soft n h → Soft n fun x => g x + h x
  | 0, _, _, ⟨C, hC⟩, ⟨D, hD⟩ => ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  | _ + 1, _, _, ⟨⟨C, hC⟩, g', d, hg'⟩, ⟨⟨D, hD⟩, h', e, hh'⟩ =>
    ⟨⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩, fun x => g' x + h' x,
      fun x => (d x).add (e x), hg'.add hh'⟩

lemma bdd_mul {C D : ℝ} (hC : ∀ x, |g x| ≤ C) (hD : ∀ x, |h x| ≤ D) (x : ℝ) :
    |g x * h x| ≤ C * D := by
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

lemma Soft.mul : ∀ {n : ℕ} {g h : ℝ → ℝ}, Soft n g → Soft n h → Soft n fun x => g x * h x
  | 0, _, _, ⟨C, hC⟩, ⟨D, hD⟩ => ⟨C * D, bdd_mul hC hD⟩
  | _ + 1, _, _, ⟨⟨C, hC⟩, g', d, hg'⟩, ⟨⟨D, hD⟩, h', e, hh'⟩ =>
    ⟨⟨C * D, bdd_mul hC hD⟩, fun x => g' x * _ + _ * h' x, fun x => (d x).mul (e x),
      (hg'.mul (Soft.down ⟨⟨D, hD⟩, h', e, hh'⟩)).add
        ((Soft.down ⟨⟨C, hC⟩, g', d, hg'⟩).mul hh')⟩

lemma Soft.sub {n : ℕ} (hg : Soft n g) (hh : Soft n h) : Soft n fun x => g x - h x := by
  have := hg.add ((Soft.const (-1) n).mul hh)
  convert this using 2; ring

lemma soft_deriv (hg : ∀ n, Soft n g) : (∀ x, HasDerivAt g (deriv g x) x) ∧ ∀ n, Soft n (deriv g) := by
  refine ⟨fun x => ?_, fun n => ?_⟩
  · obtain ⟨_, g', d, _⟩ := hg 1
    exact (d x).differentiableAt.hasDerivAt
  · obtain ⟨_, g', d, hs⟩ := hg (n + 1)
    rwa [show deriv g = g' from funext fun x => (d x).deriv]

lemma Jet.soft (h : Jet p) : ∀ n j, Soft n fun x => p j x / p 0 x := by
  have b : ∀ j, ∃ C, ∀ x, |p j x / p 0 x| ≤ C := fun j => by
    obtain ⟨C, _, hb⟩ := h.bdd j
    refine ⟨C, fun x => ?_⟩
    rw [abs_div, abs_of_pos (h.pos x), div_le_iff₀ (h.pos x)]
    exact hb x
  intro n
  induction n with
  | zero => exact b
  | succ n ih =>
    intro j
    refine ⟨b j, fun x => p (j + 1) x / p 0 x - p j x / p 0 x * (p 1 x / p 0 x), fun x => ?_,
      (ih (j + 1)).sub ((ih j).mul (ih 1))⟩
    have hp := (h.pos x).ne'
    refine ((h.der j x).div (h.der 0 x) hp).congr_deriv ?_
    rw [zero_add]
    field_simp

/-- A positive function whose logarithmic derivative has bounded derivatives of all orders. -/
theorem jet_of {β q : ℝ → ℝ} (hβ : ∀ n, Soft n β) (d : ∀ x, HasDerivAt q (β x * q x) x)
    (pos : ∀ x, 0 < q x) (m : Mild q) (ev : ∀ x, q (-x) = q x) :
    ∃ p, Jet p ∧ p 0 = q ∧ p 1 = fun x => β x * q x := by
  let A : ℕ → ℝ → ℝ := fun j => Nat.rec (fun _ => 1) (fun _ a x => deriv a x + a x * β x) j
  have hA : ∀ j n, Soft n (A j) := fun j => by
    induction j with
    | zero => exact fun n => Soft.const 1 n
    | succ j ih => exact fun n => ((soft_deriv ih).2 n).add ((ih n).mul (hβ n))
  have e1 : A 1 = β := by
    ext x
    change deriv (fun _ => (1 : ℝ)) x + 1 * β x = β x
    simp
  refine ⟨fun j x => A j x * q x, ⟨fun j x => ?_, fun x => ?_, ?_, fun j => ?_, fun x => ?_⟩, ?_, ?_⟩
  · have := ((soft_deriv (hA j)).1 x).mul (d x)
    refine this.congr_deriv ?_
    change _ = (deriv (A j) x + A j x * β x) * q x
    ring
  · change 0 < 1 * q x; rw [one_mul]; exact pos x
  · change Mild fun x => 1 * q x
    simpa using m
  · obtain ⟨C, hC⟩ := hA j 0
    refine ⟨C, (abs_nonneg _).trans (hC 0), fun x => ?_⟩
    change |A j x * q x| ≤ C * (1 * q x)
    rw [abs_mul, abs_of_pos (pos x), one_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (pos x).le
  · change 1 * q (-x) = 1 * q x; rw [ev]
  · ext x; change 1 * q x = q x; rw [one_mul]
  · ext x; change A 1 x * q x = _; rw [e1]

end jet

end GaussianRounds

#print axioms GaussianRounds.heat_time
#print axioms GaussianRounds.heat_joint
#print axioms GaussianRounds.jet_of
