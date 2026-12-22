import RoundOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Unequal groups. The end value `|y|` belongs to signs of mean zero. For a fixed other mean the
standardized sign has the end value `skew θ`. Its recursion, minimized over the starting point, never
exceeds the one for equal groups. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

/-- Absolute value with slopes `exp (-θ)` to the right and `-exp θ` to the left. -/
def skew (θ y : ℝ) : ℝ := Real.cosh θ * |y| - Real.sinh θ * y

/-- Derivative of `skew` in its parameter. -/
def turned (θ y : ℝ) : ℝ := Real.sinh θ * |y| - Real.cosh θ * y

lemma skew_zero : skew 0 = fun y => |y| := by ext y; simp [skew]

lemma cosh_sinh (θ : ℝ) : Real.cosh θ + |Real.sinh θ| = Real.exp |θ| := by
  rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_add_sinh]

lemma skew_lip (θ : ℝ) : Lip (Real.exp |θ|) (skew θ) := fun x y => by
  have e : skew θ x - skew θ y = Real.cosh θ * (|x| - |y|) - Real.sinh θ * (x - y) := by
    unfold skew; ring
  rw [e, ← cosh_sinh, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Real.cosh_pos θ)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (Real.cosh_pos θ).le
  · rw [abs_mul]

lemma slope_bdd (θ y : ℝ) : |Real.cosh θ * sgn y + -Real.sinh θ * 1| ≤ Real.exp |θ| := by
  refine (abs_add_le _ _).trans ?_
  rw [mul_one, abs_mul, abs_neg, abs_of_pos (Real.cosh_pos θ), ← cosh_sinh]
  have := mul_le_mul_of_nonneg_left (nice_abs.bdd y) (Real.cosh_pos θ).le
  linarith

lemma skew_ge (θ y : ℝ) : Real.exp (-|θ|) * |y| ≤ skew θ y := by
  have a : Real.cosh θ - |Real.sinh θ| = Real.exp (-|θ|) := by
    rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_sub_sinh]
  have b := le_abs_self (Real.sinh θ * y)
  rw [abs_mul] at b
  rw [← a, skew]; linarith

lemma turned_le (θ y : ℝ) : |turned θ y| ≤ Real.exp |θ| * |y| := by
  rw [← cosh_sinh, add_comm, add_mul]
  refine (abs_sub _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_abs, abs_of_pos (Real.cosh_pos θ)]

lemma skew_deriv (θ y : ℝ) : HasDerivAt (fun t => skew t y) (turned θ y) θ :=
  ((Real.hasDerivAt_cosh θ).mul_const _).sub ((Real.hasDerivAt_sinh θ).mul_const _)

/-- Families of Lipschitz functions with derivative `P` in the parameter, with uniform growth on
bounded sets of parameters. -/
structure Fam (F P : ℝ → ℝ → ℝ) : Prop where
  lip : ∀ T, ∃ C, 0 ≤ C ∧ ∀ θ, |θ| ≤ T → Lip C (F θ) ∧ |F θ 0| ≤ C ∧ ∀ y, |P θ y| ≤ C * (1 + |y|)
  meas : ∀ θ, Measurable (P θ)
  der : ∀ θ y, HasDerivAt (fun t => F t y) (P θ y) θ

lemma fam_skew : Fam skew turned where
  lip T := ⟨Real.exp T, (Real.exp_pos _).le, fun θ hθ => by
    have h := Real.exp_le_exp.2 hθ
    refine ⟨fun x y => (skew_lip θ x y).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)), ?_,
      fun y => (turned_le θ y).trans ?_⟩
    · simp [skew, (Real.exp_pos T).le]
    · exact mul_le_mul h (by linarith) (abs_nonneg _) (Real.exp_pos _).le⟩
  meas θ := by unfold turned; fun_prop
  der := skew_deriv

section fam
variable {F P : ℝ → ℝ → ℝ} {l : ℝ} {d : ℝ≥0}

lemma Fam.short (h : Fam F P) (θ : ℝ) : Short (F θ) := by
  obtain ⟨C, _, hC⟩ := h.lip |θ|
  exact (hC θ le_rfl).1.short

lemma Fam.grow (h : Fam F P) (θ : ℝ) : Grow (P θ) := by
  obtain ⟨C, h0, hC⟩ := h.lip |θ|
  exact ⟨h.meas θ, C, h0, (hC θ le_rfl).2.2⟩

lemma lin_exp (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    Integrable (fun z => a * (1 + |x + z|) * Real.exp (b * (1 + |x + z|))) (gau d) := by
  have m : Mild fun y : ℝ => a * (1 + |y|) * Real.exp (b * (1 + |y|)) := by
    refine ⟨by fun_prop, |a| * Real.exp b, b + 1, by linarith, fun y => ?_⟩
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : 0 ≤ 1 + |y|)]
    have e : Real.exp (b * (1 + |y|)) = Real.exp b * Real.exp (b * |y|) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp ((b + 1) * |y|) = Real.exp |y| * Real.exp (b * |y|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, e2]
    have := Real.add_one_le_exp |y|
    calc _ ≤ |a| * Real.exp |y| * (Real.exp b * Real.exp (b * |y|)) := by gcongr; linarith
      _ = _ := by ring
  exact m.int_shift d x

/-- One transition of a family. -/
theorem Fam.step (h : Fam F P) (hl : 0 ≤ l) (hd : d ≠ 0) :
    Fam (fun θ => back l d (F θ)) fun θ => tilt l d (F θ) (P θ) where
  meas θ := (tilt_cont hd (h.short θ) (h.grow θ).mild).measurable
  lip T := by
    obtain ⟨C, C0, hC⟩ := h.lip T
    obtain ⟨B, B0, hB⟩ := tilt_grow hl d C
    have s1 : Short fun y : ℝ => C + C * |y| := ⟨C, C0, fun x y => by
      have : C + C * |x| - (C + C * |y|) = C * (|x| - |y|) := by ring
      rw [this, abs_mul, abs_of_nonneg C0]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) C0⟩
    have s2 : Short fun y : ℝ => -(C + C * |y|) := by
      obtain ⟨L, h0, hL⟩ := s1
      exact ⟨L, h0, fun x y => by rw [neg_sub_neg, abs_sub_comm]; exact hL x y⟩
    set b1 := |back l d (fun y => C + C * |y|) 0|
    set b2 := |back l d (fun y => -(C + C * |y|)) 0|
    have n1 : 0 ≤ b1 := abs_nonneg _
    have n2 : 0 ≤ b2 := abs_nonneg _
    have n3 : 0 ≤ C * B := mul_nonneg C0 B0
    refine ⟨C + b1 + b2 + C * B, by positivity, fun θ hθ => ?_⟩
    obtain ⟨g1, g2, g3⟩ := hC θ hθ
    have hs := h.short θ
    refine ⟨fun x y => (back_lip hl d g1 x y).trans (mul_le_mul_of_nonneg_right (by linarith)
      (abs_nonneg _)), ?_, fun y => (hB _ _ g1 (h.meas θ) C C0 g3 y).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
    have gr : ∀ z, |F θ z| ≤ C + C * |z| := fun z => (g1.growth z).trans (by linarith)
    have a1 := back_mono hl d hs s1 (c := 0) (x := 0) (y := 0) fun z => by
      rw [add_zero, zero_add]; exact (abs_le.1 (gr z)).2
    have a2 := back_mono hl d s2 hs (c := 0) (x := 0) (y := 0) fun z => by
      rw [add_zero, zero_add]; exact (abs_le.1 (gr z)).1
    have a3 := le_abs_self (back l d (fun y => C + C * |y|) 0)
    have a4 := neg_abs_le (back l d (fun y => -(C + C * |y|)) 0)
    rw [abs_le]; constructor <;> linarith
  der θ x := by
    obtain ⟨C, C0, hC⟩ := h.lip (|θ| + 1)
    have near : ∀ t ∈ Metric.ball θ 1, |t| ≤ |θ| + 1 := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t θ
      linarith
    have gr : ∀ t ∈ Metric.ball θ 1, ∀ z, |F t z| ≤ C * (1 + |z|) := fun t ht z => by
      obtain ⟨g1, g2, -⟩ := hC t (near t ht)
      exact (g1.growth z).trans (by linarith)
    have hs := h.short θ
    unfold back
    split_ifs with h0
    · have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gau d) (x₀ := θ)
        (s := Metric.ball θ 1) (F := fun t z => F t (x + z)) (F' := fun t z => P t (x + z))
        (bound := fun z => C * (1 + |x + z|) * Real.exp (0 * (1 + |x + z|)))
        (Metric.ball_mem_nhds _ one_pos)
        (Eventually.of_forall fun t => ((h.short t).mild.int_shift d x).aestronglyMeasurable)
        (hs.mild.int_shift d x) ((h.grow θ).mild.int_shift d x).aestronglyMeasurable
        (Eventually.of_forall fun z t ht => by
          rw [zero_mul, Real.exp_zero, mul_one]
          exact (hC t (near t ht)).2.2 _) (lin_exp C le_rfl x)
        (Eventually.of_forall fun z t _ => h.der t _)
      refine key.2.congr_deriv ?_
      rw [h0, tilt_flat]; rfl
    · have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gau d) (x₀ := θ)
        (s := Metric.ball θ 1) (F := fun t z => Real.exp (l * F t (x + z)))
        (F' := fun t z => Real.exp (l * F t (x + z)) * (l * P t (x + z)))
        (bound := fun z => l * C * (1 + |x + z|) * Real.exp (l * C * (1 + |x + z|)))
        (Metric.ball_mem_nhds _ one_pos)
        (Eventually.of_forall fun t => (((h.short t).exp l).int_shift d x).aestronglyMeasurable)
        ((hs.exp l).int_shift d x)
        (((hs.exp l).mul ((Mild.const l).mul (h.grow θ).mild)).int_shift d x).aestronglyMeasurable
        (Eventually.of_forall fun z t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hl,
            mul_comm]
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((hC t (near t ht)).2.2 _) hl
          · rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (gr t ht _)) hl)
        (lin_exp (l * C) (by positivity) x)
        (Eventually.of_forall fun z t _ => ((h.der t _).const_mul l).exp)
      have hp := heat_exp_pos hs l d x
      have k2 := (key.2.log hp.ne').const_mul l⁻¹
      refine k2.congr_deriv ?_
      have e : ∫ z, Real.exp (l * F θ (x + z)) * (l * P θ (x + z)) ∂(gau d) =
          l * heat d (fun y => P θ y * Real.exp (l * F θ y)) x := by
        rw [heat, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
      rw [e, tilt]
      change l⁻¹ * (l * _ / heat d (fun y => Real.exp (l * F θ y)) x) = _
      field_simp

end fam

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0}

lemma Fam.run {F P : ℝ → ℝ → ℝ} (h : Fam F P) (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (n : ℕ) :
    ∀ k, Fam (fun θ => run l d (F θ) k n) fun θ => pull l d (F θ) (P θ) k n := by
  induction n with
  | zero => exact fun _ => h
  | succ n ih => exact fun k => (ih (k + 1)).step (hl k) (hd k)

/-- Scaling of the recursion. -/
lemma run_scale {c : ℝ} (hc : c ≠ 0) (f φ : ℝ → ℝ) (n : ℕ) : ∀ k,
    run l d (fun y => c * f y) k n = (fun y => c * run (fun i => l i * c) d f k n y) ∧
      pull l d (fun y => c * f y) φ k n = pull (fun i => l i * c) d f φ k n := by
  induction n with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ n ih =>
    intro k
    obtain ⟨h1, h2⟩ := ih (k + 1)
    constructor
    · ext x
      rw [run_succ, h1, run_succ]
      unfold back
      split_ifs with a b b
      · exact heat_smul _ _ _ _
      · exact absurd (by rw [a, zero_mul]) b
      · exact absurd ((mul_eq_zero.1 b).resolve_right hc) a
      · simp only [mul_assoc]; field_simp
    · ext x
      rw [pull_succ, h1, h2, pull_succ, tilt, tilt]
      simp only [mul_assoc]

/-- Slope of the recursion with end value `skew θ`. -/
theorem skew_slope (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (θ : ℝ) (k n : ℕ) (x : ℝ) :
    HasDerivAt (run l d (skew θ) k (n + 1))
      (pull l d (skew θ) (fun y => Real.cosh θ * sgn y + -Real.sinh θ * 1) k (n + 1) x) x := by
  set c := Real.exp |θ|
  have c0 : 0 < c := Real.exp_pos _
  have nice : Nice (fun y => c⁻¹ * skew θ y)
      fun y => c⁻¹ * (Real.cosh θ * sgn y + -Real.sinh θ * 1) := by
    refine ⟨fun x y => ?_, fun x y hxy => ?_, fun y => ?_, fun y hy => ?_⟩
    · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 c0), one_mul, inv_mul_le_iff₀ c0]
      exact skew_lip θ x y
    · have := mul_le_mul_of_nonneg_left (nice_abs.mono hxy) (Real.cosh_pos θ).le
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 c0).le
    · rw [abs_mul, abs_of_pos (inv_pos.2 c0), inv_mul_le_iff₀ c0]
      exact (slope_bdd θ y).trans (mul_one c).ge
    · refine HasDerivAt.const_mul _ ?_
      have a := ((nice_abs.der y hy).const_mul (Real.cosh θ)).sub
        ((hasDerivAt_id y).const_mul (Real.sinh θ))
      exact a.congr_deriv (by ring)
  have e : (fun y => c * (c⁻¹ * skew θ y)) = skew θ := by ext y; field_simp
  have a := run_scale (l := l) (d := d) c0.ne' (fun y => c⁻¹ * skew θ y)
    (fun y => Real.cosh θ * sgn y + -Real.sinh θ * 1) (n + 1) k
  rw [e] at a
  have b := (run_fine (c := fun _ => 0) (fun i => mul_nonneg (hl i) c0.le) hd nice k n).ders x
  rw [a.1, a.2]
  refine (b.const_mul c).congr_deriv ?_
  have g : Grow fun y => Real.cosh θ * sgn y + -Real.sinh θ * 1 :=
    .bdd (((nice_abs.mono.measurable).const_mul _).add_const _) (slope_bdd θ)
  have q := pull_comb (l := fun i => l i * c) (d := d) (fun i => mul_nonneg (hl i) c0.le) hd
    nice.short g g c⁻¹ 0 (n + 1) k x
  simp only [zero_mul, add_zero] at q
  rw [q]; field_simp

/-- The recursion lies above its end value. -/
lemma skew_le_run (hl : ∀ k, 0 ≤ l k) (θ : ℝ) (n : ℕ) : ∀ k x,
    skew θ x ≤ run l d (skew θ) k n x := by
  have lin : ∀ a : ℝ, (∀ y, a * y ≤ skew θ y) → ∀ n k x, a * x ≤ run l d (skew θ) k n x := by
    intro a ha n
    induction n with
    | zero => exact fun _ => ha
    | succ n ih =>
      intro k x
      have hs := run_short hl d (skew_lip θ).short n (k + 1)
      have b := steer_le hs (hl k) (d k) x 0
      simp only [mul_zero, add_zero] at b
      have ml : Mild fun y => a * y := (Mild.const a).mul Mild.id
      have c := heat_mono (d := d k) ml hs.mild (ih (k + 1)) x
      have e : heat (d k) (fun y => a * y) x = a * x := by
        rw [heat_smul, heat, integral_add (integrable_const _) (Mild.id.int _),
          integral_id_gaussianReal]
        simp
      rw [e] at c
      rw [run_succ]
      refine c.trans (b.trans (le_of_eq ?_))
      simp
  have s1 := Real.cosh_pos θ
  intro k x
  rcases le_total 0 x with h | h
  · refine le_trans (le_of_eq ?_) (lin (Real.cosh θ - Real.sinh θ) (fun y => ?_) n k x)
    · rw [skew, abs_of_nonneg h]; ring
    · have := mul_le_mul_of_nonneg_left (le_abs_self y) s1.le
      unfold skew; linarith
  · refine le_trans (le_of_eq ?_) (lin (-Real.cosh θ - Real.sinh θ) (fun y => ?_) n k x)
    · rw [skew, abs_of_nonpos h]; ring
    · have := mul_le_mul_of_nonneg_left (neg_abs_le y) s1.le
      unfold skew; linarith

/-- At a minimum of the recursion the derivative in the parameter has the sign that favors equal
groups. -/
theorem turned_nonpos (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) {θ x : ℝ} (hθ : 0 ≤ θ) (n k : ℕ)
    (hm : ∀ y, run l d (skew θ) k (n + 1) x ≤ run l d (skew θ) k (n + 1) y)
    (h0 : θ = 0 → 0 ≤ x) : pull l d (skew θ) (turned θ) k (n + 1) x ≤ 0 := by
  set f : ℝ → ℝ := fun y => Real.cosh θ * |y|
  have hf : Short f := by
    refine ⟨Real.cosh θ, (Real.cosh_pos θ).le, fun x y => ?_⟩
    simp only [f]
    rw [← mul_sub, abs_mul, abs_of_pos (Real.cosh_pos θ)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (Real.cosh_pos θ).le
  have he : ∀ x, f (-x) = f x := fun x => by simp only [f, abs_neg]
  have hs := (skew_lip θ).short
  have sl : ∀ φ, pull l d (skew θ) φ k (n + 1) x = pull l d f φ k (n + 1)
      (x - Real.sinh θ * ∑ i ∈ Finset.Ico k (k + (n + 1)), l i * d i) := fun φ =>
    (run_slide hl hf φ (Real.sinh θ) (n + 1) k).2 x
  set z := x - Real.sinh θ * ∑ i ∈ Finset.Ico k (k + (n + 1)), l i * d i with hz
  -- the four test functions
  set p : ℝ → ℝ := fun y => if 0 < y then 1 else 0 with hp
  set q : ℝ → ℝ := fun y => if y < 0 then 1 else 0 with hq
  set P : ℝ → ℝ := fun y => max y 0 with hP
  set Q : ℝ → ℝ := fun y => max (-y) 0 with hQ
  set o : ℝ → ℝ := fun y => if y = 0 then 1 else 0 with ho
  have gp : Grow p := .bdd (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
    (C := 1) fun y => by simp only [p]; split_ifs <;> simp
  have gq : Grow q := .bdd (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    (C := 1) fun y => by simp only [q]; split_ifs <;> simp
  have go : Grow o := .bdd (Measurable.ite (measurableSet_singleton 0) measurable_const
    measurable_const) (C := 1) fun y => by simp only [o]; split_ifs <;> simp
  have g1 : Grow fun _ : ℝ => (1 : ℝ) := .bdd measurable_const (C := 1) fun y => by simp
  have gP : Grow P := ⟨by fun_prop, 1, zero_le_one, fun y => by
    simp only [P]
    rw [abs_of_nonneg (le_max_right _ _), one_mul]
    exact max_le (by linarith [le_abs_self y]) (by positivity)⟩
  have gQ : Grow Q := ⟨by fun_prop, 1, zero_le_one, fun y => by
    simp only [Q]
    rw [abs_of_nonneg (le_max_right _ _), one_mul]
    exact max_le (by linarith [neg_abs_le y]) (by positivity)⟩
  set A := pull l d f p k (n + 1)
  set M := pull l d f P k (n + 1)
  have fA : pull l d f q k (n + 1) z = A (-z) := by
    simp only [A]; rw [pull_flip he]
    congr 1; ext y; simp only [q, p, neg_pos]
  have fM : pull l d f Q k (n + 1) z = M (-z) := by
    simp only [M]; rw [pull_flip he]
  have sum : A z + A (-z) = 1 := by
    have a := pull_comb hl hd hf gp gq 1 1 (n + 1) k z
    have b := pull_comb hl hd hf g1 go 1 (-1) (n + 1) k z
    have e : (fun y => 1 * p y + 1 * q y) = fun y => 1 * (1 : ℝ) + -1 * o y := by
      ext y; simp only [p, q, o]
      rcases lt_trichotomy y 0 with h | h | h
      · simp [h, h.not_gt, h.ne]
      · simp [h]
      · simp [h, h.not_gt, h.ne']
    rw [e, b, pull_const hl hf, pull_point hd, fA] at a
    linarith
  -- the minimum
  have st : Real.cosh θ * (A z - A (-z)) = Real.sinh θ := by
    have a := (IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hm) (skew_slope hl hd θ k n x))
    have gs : Grow sgn := .bdd nice_abs.mono.measurable (C := 1) nice_abs.bdd
    rw [sl, pull_comb hl hd hf gs g1, pull_const hl hf] at a
    have b := pull_comb hl hd hf gp gq 1 (-1) (n + 1) k z
    have c := pull_comb hl hd hf gs go 1 (-1) (n + 1) k z
    have e : (fun y => 1 * p y + -1 * q y) = fun y => 1 * sgn y + -1 * o y := by
      ext y; simp only [p, q, o, sgn]
      rcases lt_trichotomy y 0 with h | h | h
      · simp [h, h.not_gt, h.ne, h.not_ge]
      · simp [h]
      · simp [h, h.not_gt, h.ne', h.le]
    rw [e, c, pull_point hd, fA] at b
    have : pull l d f sgn k (n + 1) z = A z - A (-z) := by linarith
    rw [this] at a
    linarith
  have cp := Real.cosh_pos θ
  have mono : ∀ x y, x ≤ y → A x ≤ A y := fun x y hxy => by
    have a := pull_order hl hd hf gp g1 (fun y z hyz => by
      simp only [p]
      split_ifs with h1 h2 h2 <;> linarith) (n + 1) k x y hxy
    rw [pull_const hl hf] at a
    linarith
  have z0 : 0 ≤ z := by
    rcases hθ.eq_or_lt with h | h
    · have := h0 h.symm
      rw [hz, ← h]; simpa using this
    · by_contra hn
      have a := mono z (-z) (by linarith [not_le.1 hn])
      have b : 0 < Real.sinh θ := Real.sinh_pos_iff.2 h
      nlinarith
  have ord := pull_order hl hd hf gP gp (fun y z hyz => by
    simp only [P, p]
    rcases le_or_gt y 0 with h1 | h1
    · rw [max_eq_right h1, if_neg (not_lt.2 h1)]; simp
    · rw [if_pos (h1.trans_le hyz), if_pos h1, mul_one, mul_one]
      exact max_le_max hyz le_rfl) (n + 1) k (-z) z (by linarith)
  have tn : pull l d f (turned θ) k (n + 1) z =
      (Real.sinh θ - Real.cosh θ) * M z + (Real.sinh θ + Real.cosh θ) * M (-z) := by
    have e : turned θ = fun y => (Real.sinh θ - Real.cosh θ) * P y +
        (Real.sinh θ + Real.cosh θ) * Q y := by
      ext y; simp only [turned, P, Q]
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    rw [e, pull_comb hl hd hf gP gQ, fM]
  rw [sl, tn]
  have s0 : 0 ≤ Real.sinh θ := Real.sinh_nonneg_iff.2 hθ
  have cs := Real.cosh_sq θ
  have lt : Real.sinh θ < Real.cosh θ := Real.sinh_lt_cosh θ
  change M (-z) * A z ≤ M z * A (-z) at ord
  -- weights of the two sides
  have w1 : A z * (Real.cosh θ - Real.sinh θ) = A (-z) * (Real.cosh θ + Real.sinh θ) := by
    linear_combination st - Real.sinh θ * sum
  have az : 0 < A z := by nlinarith
  have fin : A z * ((Real.sinh θ - Real.cosh θ) * M z + (Real.sinh θ + Real.cosh θ) * M (-z)) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left ord (by linarith : 0 ≤ Real.cosh θ + Real.sinh θ)
    have e : A z * ((Real.sinh θ - Real.cosh θ) * M z) =
        -(M z * (A (-z) * (Real.cosh θ + Real.sinh θ))) := by rw [← w1]; ring
    rw [mul_add, e]; linarith
  exact nonpos_of_mul_nonpos_right fin az

/-- Minima of the recursion drop at the rate that holds at every minimum. -/
theorem skew_drop (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (n k : ℕ) {a b κ : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hκ : ∀ t ∈ Ico a b, ∀ x, (∀ y, run l d (skew t) k (n + 1) x ≤
      run l d (skew t) k (n + 1) y) → (t = 0 → 0 ≤ x) →
        pull l d (skew t) (turned t) k (n + 1) x ≤ -κ) :
    ∃ x, (∀ y, run l d (skew b) k (n + 1) x ≤ run l d (skew b) k (n + 1) y) ∧
      ∀ y, run l d (skew b) k (n + 1) x ≤ run l d (skew a) k (n + 1) y - κ * (b - a) := by
  have fam := fam_skew.run hl hd (n + 1) k
  set H : ℝ → ℝ → ℝ := fun θ => run l d (skew θ) k (n + 1)
  have cont : ∀ t, Continuous (H t) := fun t => (fam.short t).cont
  have low : ∀ t x, Real.exp (-|t|) * |x| ≤ H t x := fun t x =>
    (skew_ge t x).trans (skew_le_run hl t (n + 1) k x)
  have ex : ∀ t, ∃ x, (∀ y, H t x ≤ H t y) ∧ (t = 0 → 0 ≤ x) := by
    intro t
    have co : Tendsto (H t) (cocompact ℝ) atTop := by
      refine tendsto_atTop_mono (low t) ?_
      exact (tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop (Real.exp_pos _)
    obtain ⟨x, hx⟩ := (cont t).exists_forall_le co
    by_cases h : t = 0
    · subst h
      refine ⟨|x|, fun y => ?_, fun _ => abs_nonneg x⟩
      have ev : H 0 (-x) = H 0 x := by
        simp only [H]; rw [skew_zero]; exact run_even (fun x => abs_neg x) (n + 1) k x
      rcases abs_choice x with e | e <;> rw [e]
      · exact hx y
      · rw [ev]; exact hx y
    · exact ⟨x, hx, fun h' => absurd h' h⟩
  choose x hx h0 using ex
  have hb : 0 ≤ b := ha.trans hab
  obtain ⟨C, C0, hC⟩ := fam.lip b
  have ab : ∀ t ∈ Icc a b, |t| ≤ b := fun t ht => by
    rw [abs_of_nonneg (ha.trans ht.1)]; exact ht.2
  set B := Real.exp b * C
  have xb : ∀ t ∈ Icc a b, |x t| ≤ B := fun t ht => by
    have a := (low t (x t)).trans ((hx t 0).trans ((le_abs_self _).trans (hC t (ab t ht)).2.1))
    have b := Real.exp_le_exp.2 (neg_le_neg (ab t ht))
    have c := (mul_le_mul_of_nonneg_right b (abs_nonneg (x t))).trans a
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at c
    exact c
  have step : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ y, |H t y - H s y| ≤ C * (1 + |y|) * |t - s| := by
    intro s hs t ht y
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => H t y)
      (f' := fun t => pull l d (skew t) (turned t) k (n + 1) y) (C := C * (1 + |y|))
      (fun t _ => (fam.der t y).hasDerivWithinAt)
      (fun t ht => (hC t (ab t ht)).2.2 y) hs ht
    simpa [Real.norm_eq_abs] using this
  set G : ℝ → ℝ := fun t => H t (x t)
  have le : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, G t ≤ G s + C * (1 + B) * |t - s| := fun s hs t ht => by
    have a := hx t (x s)
    have b := (abs_le.1 (step s hs t ht (x s))).2
    have c : C * (1 + |x s|) * |t - s| ≤ C * (1 + B) * |t - s| := by
      have := xb s hs
      gcongr
    simp only [G]; linarith
  have B0 : 0 ≤ B := by positivity
  have gc : ContinuousOn G (Icc a b) := by
    refine LipschitzOnWith.continuousOn (K := (C * (1 + B)).toNNReal) ?_
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    have a := le s hs t ht
    have b := le t ht s hs
    rw [abs_sub_comm] at a
    rw [Real.coe_toNNReal _ (by positivity)]
    constructor <;> linarith
  have line : ∀ t, HasDerivAt (fun t => G a - κ * (t - a)) (-κ) t := fun t => by
    have := (((hasDerivAt_id t).sub_const a).const_mul κ).const_sub (G a)
    simpa using this
  have key := image_le_of_liminf_slope_right_le_deriv_boundary gc (B := fun t => G a - κ * (t - a))
    (B' := fun _ => -κ) (by simp) (fun t _ => (line t).continuousAt.continuousWithinAt)
    (fun t _ => (line t).hasDerivWithinAt)
    fun t ht r hr => by
      have dn := hκ t ht (x t) (hx t) (h0 t)
      have sl := hasDerivAt_iff_tendsto_slope.1 (fam.der t (x t))
      have ev := (sl.mono_left (nhdsWithin_mono t (t := {t}ᶜ) (s := Ioi t) fun s hs => ne_of_gt (mem_Ioi.1 hs))).eventually
        (gt_mem_nhds (dn.trans_lt hr))
      refine ((ev.and self_mem_nhdsWithin).mono fun s hs => ?_).frequently
      refine lt_of_le_of_lt ?_ hs.1
      rw [slope_def_field, slope_def_field]
      have : t < s := hs.2
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      exact sub_le_sub_right (hx s (x t)) _
  refine ⟨x b, hx b, fun y => (key (right_mem_Icc.2 hab)).trans ?_⟩
  exact sub_le_sub_right (hx a y) _

/-- **Unequal groups do no better.** For every parameter some starting point of the recursion with
end value `skew θ` has at most the value of the symmetric recursion at the origin. -/
theorem skew_min (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (n k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ x, run l d (skew θ) k (n + 1) x ≤ run l d (fun x => |x|) k (n + 1) 0 := by
  obtain ⟨x, -, hx⟩ := skew_drop hl hd n k (κ := 0) le_rfl hθ fun t ht x hx h0 => by
    rw [neg_zero]; exact turned_nonpos hl hd ht.1 n k hx h0
  refine ⟨x, (hx 0).trans (le_of_eq ?_)⟩
  rw [skew_zero]; ring

end GaussianRounds

#print axioms GaussianRounds.skew_min
