import RoundOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Functions whose logarithm is convex up to a square, under Gaussian averages. A shift of the starting
point of a weighted average moves its end by a definite part of the shift. Also elementary bounds for the
recursion and its averages. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {d : ℝ≥0} {G K φ ψ g : ℝ → ℝ} {C D : ℝ}

/-- The function `log G + C y² / 2` is convex, written with products of values. -/
def Semi (C : ℝ) (G : ℝ → ℝ) : Prop := ∀ η, 0 ≤ η → ∀ v w, v ≤ w →
  G (v + η) * G w ≤ G (w + η) * G v * Real.exp (C * η * (w - v))

lemma Semi.mul (hG : Semi C G) (hK : Semi D K) (g0 : ∀ y, 0 ≤ G y) (k0 : ∀ y, 0 ≤ K y) :
    Semi (C + D) fun y => G y * K y := fun η hη v w hvw => by
  have a := mul_le_mul (hG η hη v w hvw) (hK η hη v w hvw) (mul_nonneg (k0 _) (k0 _))
    (mul_nonneg (mul_nonneg (g0 _) (g0 _)) (Real.exp_pos _).le)
  have e : Real.exp ((C + D) * η * (w - v)) =
      Real.exp (C * η * (w - v)) * Real.exp (D * η * (w - v)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  exact le_trans (le_of_eq (by ring)) (a.trans (le_of_eq (by ring)))

lemma Semi.weaken (hG : Semi C G) (g0 : ∀ y, 0 ≤ G y) (h : C ≤ D) : Semi D G := fun η hη v w hvw => by
  refine (hG η hη v w hvw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (mul_nonneg (g0 _) (g0 _)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hη) (by linarith)

lemma line_exp (a : ℝ) : Mild fun y : ℝ => Real.exp (a * y) := by
  have : Short fun z : ℝ => z := ⟨1, zero_le_one, fun x y => by simp⟩
  exact this.exp a

lemma flat_short : Short fun _ : ℝ => (0 : ℝ) := ⟨0, le_rfl, fun x y => by simp⟩

/-- Averages keep an increasing ratio. -/
lemma heat_order (hd : d ≠ 0) (hφ : Mild φ) (hψ : Mild ψ)
    (h : ∀ y z, y ≤ z → φ y * ψ z ≤ φ z * ψ y) {x y : ℝ} (hxy : x ≤ y) :
    heat d φ x * heat d ψ y ≤ heat d φ y * heat d ψ x := by
  have := tilt_order (l := 0) hd flat_short hφ hψ h hxy
  simpa only [tilt_flat] using this

/-- An average from a point ahead is an exponentially weighted average. -/
lemma heat_ahead (hd : d ≠ 0) (F : ℝ → ℝ) (x δ : ℝ) : heat d F (x + δ) =
    Real.exp (-(δ ^ 2 / (2 * d)) - δ / d * x) * heat d (fun y => F y * Real.exp (δ / d * y)) x := by
  rw [heat_move hd, heat, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  have e : Real.exp (-(δ ^ 2 / (2 * d))) * Real.exp (δ / d * z) =
      Real.exp (-(δ ^ 2 / (2 * d)) - δ / d * x) * Real.exp (δ / d * (x + z)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination F (x + z) * e

lemma ahead_mild (hG : Mild G) (η a : ℝ) : Mild fun y => G (y + η) * Real.exp (a * y) := by
  have := (hG.shift η).mul (line_exp a)
  simpa only [add_comm η] using this

lemma heat_two (hd : d ≠ 0) (F : ℝ → ℝ) (x η δ : ℝ) : heat d F (x + (η + δ)) =
    Real.exp (-(δ ^ 2 / (2 * d)) - δ / d * x) *
      heat d (fun y => F (y + η) * Real.exp (δ / d * y)) x := by
  rw [← heat_ahead hd (fun y => F (y + η)), heat, heat]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  congr 1; ring

lemma semi_core (hd : d ≠ 0) (hG : Mild G) {η δ : ℝ}
    (h : ∀ v w, v ≤ w → G (v + η) * G w ≤ G (w + η) * G v * Real.exp (δ / d * (w - v))) {v w : ℝ}
    (hvw : v ≤ w) : heat d G (v + (η + δ)) * heat d G w ≤
      heat d G (w + (η + δ)) * heat d G v * Real.exp (δ / d * (w - v)) := by
  have o := heat_order hd (ahead_mild hG η (δ / d)) hG (fun y z hyz => by
    have a := mul_le_mul_of_nonneg_right (h y z hyz) (Real.exp_pos (δ / d * y)).le
    have e : Real.exp (δ / d * (z - y)) * Real.exp (δ / d * y) = Real.exp (δ / d * z) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ = G (y + η) * G z * Real.exp (δ / d * y) := by ring
      _ ≤ _ := a
      _ = G (z + η) * G y * (Real.exp (δ / d * (z - y)) * Real.exp (δ / d * y)) := by ring
      _ = _ := by rw [e]; ring) hvw
  rw [heat_two hd, heat_two hd]
  have e : Real.exp (-(δ ^ 2 / (2 * d)) - δ / d * w) * Real.exp (δ / d * (w - v)) =
      Real.exp (-(δ ^ 2 / (2 * d)) - δ / d * v) := by rw [← Real.exp_add]; congr 1; ring
  have a := mul_le_mul_of_nonneg_left o (Real.exp_pos (-(δ ^ 2 / (2 * d)) - δ / d * v)).le
  refine le_trans (le_of_eq (by ring)) (a.trans (le_of_eq ?_))
  rw [← e]; ring

/-- One Gaussian average makes every nonnegative function log-convex up to a square. -/
theorem semi_first (hd : d ≠ 0) (hG : Mild G) (g0 : ∀ y, 0 ≤ G y) : Semi (1 / d) (heat d G) :=
  fun η hη v w hvw => by
    have d0 := d_pos hd
    have a := semi_core hd hG (η := 0) (δ := η) (fun v w hvw => by
      rw [add_zero, add_zero, mul_comm (G v)]
      refine le_mul_of_one_le_right (mul_nonneg (g0 _) (g0 _)) (Real.one_le_exp ?_)
      exact mul_nonneg (by positivity) (by linarith)) hvw
    rw [zero_add] at a
    refine a.trans (le_of_eq ?_)
    congr 2; ring

/-- Further averages improve the constant. -/
theorem Semi.heat (h : Semi C G) (hC : 0 ≤ C) (hd : d ≠ 0) (hG : Mild G) :
    Semi (C / (1 + C * d)) (heat d G) := fun η hη v w hvw => by
  have d0 := d_pos hd
  have p : 0 < 1 + C * d := by positivity
  have e1 : η / (1 + C * d) + C * d * (η / (1 + C * d)) = η := by field_simp
  have e2 : C * d * (η / (1 + C * d)) / d = C * (η / (1 + C * d)) := by field_simp
  have a := semi_core hd hG (η := η / (1 + C * d)) (δ := C * d * (η / (1 + C * d))) (fun v w hvw => by
    rw [e2]; exact h _ (by positivity) v w hvw) hvw
  rw [e1, e2] at a
  refine a.trans (le_of_eq ?_)
  congr 2; ring

/-- **A shift of the starting point moves the end.** -/
theorem semi_ahead (hd : d ≠ 0) (hG : Mild G) (hg : Mild g) (mg : Monotone g) (h : Semi C G)
    (hC : 0 ≤ C) {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    heat d (fun y => g (y + η / (1 + C * d)) * G y) x * heat d G (x + η) ≤
      heat d (fun y => g y * G y) (x + η) * heat d G x := by
  have d0 := d_pos hd
  have p : 0 < 1 + C * d := by positivity
  set η' := η / (1 + C * d) with hη'
  have η0 : 0 ≤ η' := by positivity
  set δ := C * d * η' with hδ
  have e1 : η = η' + δ := by rw [hδ, hη']; field_simp
  have e2 : δ / d = C * η' := by rw [hδ]; field_simp
  have m1 : Mild fun y => G (y + η') * Real.exp (δ / d * y) := ahead_mild hG _ _
  have m2 : Mild fun y => g (y + η') := by simpa only [add_comm η'] using hg.shift η'
  have a := assoc (ν := gau d) (m1.int_shift d x) (hG.int_shift d x)
    ((m1.mul m2).int_shift d x) ((hG.mul m2).int_shift d x)
    (w := fun z => g (x + z + η')) (fun z w hzw => mg (by linarith)) (fun z w hzw => by
      have b := mul_le_mul_of_nonneg_right (h η' η0 (x + z) (x + w) (by linarith))
        (Real.exp_pos (δ / d * (x + z))).le
      have e : Real.exp (C * η' * (x + w - (x + z))) * Real.exp (δ / d * (x + z)) =
          Real.exp (δ / d * (x + w)) := by rw [e2, ← Real.exp_add]; congr 1; ring
      calc _ = G (x + z + η') * G (x + w) * Real.exp (δ / d * (x + z)) := by ring
        _ ≤ _ := b
        _ = G (x + w + η') * G (x + z) *
            (Real.exp (C * η' * (x + w - (x + z))) * Real.exp (δ / d * (x + z))) := by ring
        _ = _ := by rw [e]; ring)
  have q1 : heat d G (x + η) = Real.exp (-(δ ^ 2 / (2 * d)) - δ / d * x) *
      ∫ z, G (x + z + η') * Real.exp (δ / d * (x + z)) ∂(gau d) := by rw [e1, heat_two hd]; rfl
  have q2 : heat d (fun y => g y * G y) (x + η) = Real.exp (-(δ ^ 2 / (2 * d)) - δ / d * x) *
      ∫ z, G (x + z + η') * Real.exp (δ / d * (x + z)) * g (x + z + η') ∂(gau d) := by
    rw [e1, heat_two hd, heat]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have q3 : heat d (fun y => g (y + η') * G y) x = ∫ z, G (x + z) * g (x + z + η') ∂(gau d) :=
    integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have q4 : heat d G x = ∫ z, G (x + z) ∂(gau d) := rfl
  rw [q1, q2, q3, q4]
  have := mul_le_mul_of_nonneg_left a (Real.exp_pos (-(δ ^ 2 / (2 * d)) - δ / d * x)).le
  linarith

section bounds
variable {f : ℝ → ℝ} {l : ℝ}

lemma exp_line (d : ℝ≥0) (hd : d ≠ 0) (l : ℝ) :
    ∫ z, Real.exp (l * z) ∂(gau d) = Real.exp (l ^ 2 * d / 2) := by
  have d0 := d_pos hd
  have a := heat_move hd (fun _ => (1 : ℝ)) 0 (l * d)
  rw [heat_const] at a
  have e : l * d / d = l := by field_simp
  simp only [one_mul, e] at a
  have k : Real.exp (l ^ 2 * d / 2) * Real.exp (-((l * d) ^ 2 / (2 * d))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; field_simp; ring
  calc _ = (Real.exp (l ^ 2 * d / 2) * Real.exp (-((l * d) ^ 2 / (2 * d)))) *
        ∫ z, Real.exp (l * z) ∂(gau d) := by rw [k, one_mul]
    _ = _ := by rw [mul_assoc, ← a, mul_one]

/-- Opposite exponentials of a function with slopes at most one. -/
lemma heat_pair (hd : d ≠ 0) (hf : Lip 1 f) (l x : ℝ) :
    heat d (fun y => Real.exp (l * f y)) x * heat d (fun y => Real.exp (-l * f y)) x ≤
      Real.exp (l ^ 2 * d) := by
  set ν := gau d
  have i1 := (hf.short.exp l).int_shift d x
  have i2 := (hf.short.exp (-l)).int_shift d x
  have j1 := (line_exp l).int d
  have j2 := (line_exp (-l)).int d
  have p : ∀ q : ℝ × ℝ, Real.exp (l * f (x + q.1)) * Real.exp (-l * f (x + q.2)) +
      Real.exp (-l * f (x + q.1)) * Real.exp (l * f (x + q.2)) ≤
        Real.exp (l * q.1) * Real.exp (-l * q.2) + Real.exp (-l * q.1) * Real.exp (l * q.2) :=
    fun q => by
      have c : ∀ a b : ℝ, Real.exp (l * a) * Real.exp (-l * b) + Real.exp (-l * a) * Real.exp (l * b) =
          2 * Real.cosh (l * (a - b)) := fun a b => by
        rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
        have e1 : l * a + -l * b = l * (a - b) := by ring
        have e2 : -l * a + l * b = -(l * (a - b)) := by ring
        rw [e1, e2]; ring
      rw [c, c]
      refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 ?_) (by norm_num)
      rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg l)
      simpa using hf (x + q.1) (x + q.2)
  have t := integral_mono ((i1.mul_prod i2).add (i2.mul_prod i1)) ((j1.mul_prod j2).add (j2.mul_prod j1))
    p
  rw [integral_add' (i1.mul_prod i2) (i2.mul_prod i1),
    integral_add' (j1.mul_prod j2) (j2.mul_prod j1),
    integral_prod_mul (fun z => Real.exp (l * f (x + z))) fun z => Real.exp (-l * f (x + z)),
    integral_prod_mul (fun z => Real.exp (-l * f (x + z))) fun z => Real.exp (l * f (x + z)),
    integral_prod_mul (fun z => Real.exp (l * z)) fun z => Real.exp (-l * z),
    integral_prod_mul (fun z => Real.exp (-l * z)) fun z => Real.exp (l * z),
    exp_line d hd, exp_line d hd] at t
  have e : Real.exp (l ^ 2 * d / 2) * Real.exp ((-l) ^ 2 * d / 2) = Real.exp (l ^ 2 * d) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_comm (Real.exp ((-l) ^ 2 * d / 2)), e] at t
  unfold heat
  linarith

/-- One transition is bounded below by the free average of the square root. -/
lemma tilt_root (hd : d ≠ 0) (hf : Lip 1 f) (l : ℝ) (hφ : Mild φ) (h0 : ∀ y, 0 ≤ φ y)
    (hr : Mild fun y => √(φ y)) (x : ℝ) :
    heat d (fun y => √(φ y)) x ^ 2 ≤ Real.exp (l ^ 2 * d) * tilt l d f φ x := by
  set P := heat d (fun y => φ y * Real.exp (l * f y)) x with hP
  set Q := heat d (fun y => Real.exp (-l * f y)) x with hQ
  set N := heat d (fun y => √(φ y)) x with hN
  have Z0 : 0 < heat d (fun y => Real.exp (l * f y)) x := heat_exp_pos hf.short l d x
  have m1 := hφ.mul (hf.short.exp l)
  have m2 := hf.short.exp (-l)
  have key : ∀ s : ℝ, 0 ≤ P * (s * s) + -(2 * N) * s + Q := fun s => by
    have e : P * (s * s) + -(2 * N) * s + Q = heat d (fun y => (s * s * (φ y * Real.exp (l * f y)) +
        -(2 * s) * √(φ y)) + Real.exp (-l * f y)) x := by
      rw [heat_add (((Mild.const _).mul m1).add ((Mild.const _).mul hr)) m2,
        heat_add ((Mild.const _).mul m1) ((Mild.const _).mul hr), heat_smul, heat_smul]; ring
    rw [e]
    refine integral_nonneg fun z => ?_
    simp only
    set y := x + z
    set b := Real.exp (l * f y / 2)
    have b0 : 0 < b := Real.exp_pos _
    have b1 : Real.exp (l * f y) = b ^ 2 := by rw [pow_two, ← Real.exp_add]; congr 1; ring
    have b2 : Real.exp (-l * f y) = b⁻¹ ^ 2 := by
      rw [← Real.exp_neg, pow_two, ← Real.exp_add]; congr 1; ring
    have a := Real.sq_sqrt (h0 y)
    have k : s * s * (φ y * b ^ 2) + -(2 * s) * √(φ y) + b⁻¹ ^ 2 = (√(φ y) * b * s - b⁻¹) ^ 2 := by
      have : b * b⁻¹ = 1 := mul_inv_cancel₀ b0.ne'
      calc _ = s * s * (√(φ y) ^ 2 * b ^ 2) - 2 * s * √(φ y) * (b * b⁻¹) + b⁻¹ ^ 2 := by
            rw [a, this]; ring
        _ = _ := by ring
    rw [b1, b2, k]; positivity
  have disc := discrim_le_zero key
  unfold discrim at disc
  have pq : N ^ 2 ≤ P * Q := by linarith [show (-(2 * N)) ^ 2 = 4 * N ^ 2 by ring]
  have pair := heat_pair hd hf l x
  have P0 : 0 ≤ P := integral_nonneg fun z => mul_nonneg (h0 _) (Real.exp_pos _).le
  have t : tilt l d f φ x = P / heat d (fun y => Real.exp (l * f y)) x := rfl
  rw [t]
  refine pq.trans ?_
  rw [mul_div_assoc', le_div_iff₀ Z0]
  have := mul_le_mul_of_nonneg_left pair P0
  linarith

/-- One step of the recursion lies little above the free average. -/
lemma back_le_heat (hd : d ≠ 0) (hf : Lip 1 f) (hl : 0 ≤ l) (x : ℝ) :
    back l d f x ≤ heat d f x + l * d := by
  rcases hl.eq_or_lt with h | h
  · rw [← h]; simp [back]
  have Z := heat_exp_pos hf.short l d x
  have e := exp_back' hf.short l d x
  set m := heat d f x
  -- the opposite exponential
  have j : Real.exp (-l * m) ≤ heat d (fun y => Real.exp (-l * f y)) x := by
    have a : heat d (fun y => Real.exp (-l * m) * (1 + l * m) + -(l * Real.exp (-l * m)) * f y) x ≤
        heat d (fun y => Real.exp (-l * f y)) x := by
      refine heat_mono ((Mild.const _).add ((Mild.const _).mul hf.short.mild)) (hf.short.exp _)
        (fun y => ?_) x
      have b := Real.add_one_le_exp (-l * f y + l * m)
      have c : Real.exp (-l * f y) = Real.exp (-l * m) * Real.exp (-l * f y + l * m) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [c]
      have := mul_le_mul_of_nonneg_left b (Real.exp_pos (-l * m)).le
      linarith
    rw [heat_add (Mild.const _) ((Mild.const _).mul hf.short.mild), heat_const, heat_smul] at a
    refine le_trans (le_of_eq ?_) a
    ring
  have pair := heat_pair hd hf l x
  have k : Real.exp (l * back l d f x) * Real.exp (-l * m) ≤ Real.exp (l ^ 2 * d) := by
    rw [e]; exact (mul_le_mul_of_nonneg_left j Z.le).trans pair
  rw [← Real.exp_add, Real.exp_le_exp] at k
  have : l * back l d f x ≤ l * (m + l * d) := by linarith
  exact le_of_mul_le_mul_left this h

/-- Jensen for one step of the recursion. -/
lemma tilt_le_gap {f g : ℝ → ℝ} (hf : Short f) (hg : Short g) (hl : 0 ≤ l) (d : ℝ≥0) (x : ℝ) :
    tilt l d f (fun y => g y - f y) x ≤ back l d g x - back l d f x := by
  rcases hl.eq_or_lt with h | h
  · rw [← h, tilt_flat, heat_sub hg.mild hf.mild]; simp [back]
  have Z := heat_exp_pos hf l d x
  set m := tilt l d f (fun y => g y - f y) x with hm
  have e : heat d (fun y => (g y - f y) * Real.exp (l * f y)) x =
      m * heat d (fun y => Real.exp (l * f y)) x := by rw [hm, tilt, div_mul_cancel₀ _ Z.ne']
  have m1 := hf.exp l
  have m2 := (hg.mild.sub hf.mild).mul m1
  have a : heat d (fun y => Real.exp (l * m) * (1 - l * m) * Real.exp (l * f y) +
      Real.exp (l * m) * l * ((g y - f y) * Real.exp (l * f y))) x ≤
        heat d (fun y => Real.exp (l * g y)) x := by
    refine heat_mono (((Mild.const _).mul m1).add ((Mild.const _).mul m2)) (hg.exp l) (fun y => ?_) x
    have b := Real.add_one_le_exp (l * (g y - f y) - l * m)
    have c : Real.exp (l * g y) = Real.exp (l * m) * Real.exp (l * f y) *
        Real.exp (l * (g y - f y) - l * m) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [c]
    have := mul_le_mul_of_nonneg_left b
      (mul_pos (Real.exp_pos (l * m)) (Real.exp_pos (l * f y))).le
    linarith
  rw [heat_add ((Mild.const _).mul m1) ((Mild.const _).mul m2), heat_smul, heat_smul, e,
    ← exp_back' hf, ← exp_back' hg] at a
  have k : Real.exp (l * m) * Real.exp (l * back l d f x) ≤ Real.exp (l * back l d g x) :=
    le_trans (le_of_eq (by ring)) a
  rw [← Real.exp_add, Real.exp_le_exp] at k
  have : l * m ≤ l * (back l d g x - back l d f x) := by linarith
  exact le_of_mul_le_mul_left this h

end bounds

end GaussianRounds
