import RoundSign
import RoundSpread

/-! Feedback along a fine grid collects the value of the recursion up to a small loss. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

lemma exp_two (u : ℝ) : Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
  have e : Complex.exp u - ∑ m ∈ Finset.range 2, (u : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp u - (1 + u) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  linarith [(abs_le.1 h).2]

lemma exp_three (u : ℝ) : Real.exp u ≤ 1 + u + u ^ 2 / 2 + |u| ^ 3 * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 3
  have e : Complex.exp u - ∑ m ∈ Finset.range 3, (u : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp u - (1 + u + u ^ 2 / 2) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  linarith [(abs_le.1 h).2]

/-- Moment used for all remainders. -/
def room (L : ℝ) : ℝ := ∫ z, (1 + |z|) ^ 4 * Real.exp (L * |z|) ∂(gau 1)

lemma room_mild (L : ℝ) : Mild fun z => (1 + |z|) ^ 4 * Real.exp (L * |z|) := by
  have h1 : Mild fun z : ℝ => 1 + |z| := (Mild.const 1).add lip_abs.short.mild
  have h2 := (h1.sq).sq
  have e : (fun z : ℝ => ((1 + |z|) ^ 2) ^ 2) = fun z => (1 + |z|) ^ 4 := by ext z; ring
  rw [e] at h2
  exact h2.mul (lip_abs.short.exp L)

lemma room_nonneg (L : ℝ) : 0 ≤ room L := integral_nonneg fun _ => by positivity

lemma heat_scale (d : ℝ≥0) {F : ℝ → ℝ} (hF : Measurable F) (x : ℝ) :
    heat d F x = ∫ z, F (x + √d * z) ∂(gau 1) := by
  have h : (gau 1).map (fun z => √d * z) = gau d := by
    rw [gau, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  have hm : AEStronglyMeasurable (fun z => F (x + z)) ((gau 1).map fun z => √d * z) :=
    (hF.comp (measurable_const_add x)).aestronglyMeasurable
  rw [heat, ← h, integral_map (by fun_prop) hm]

lemma Mild.scale {F : ℝ → ℝ} (h : Mild F) (x r : ℝ) : Mild fun z => F (x + r * z) := by
  obtain ⟨hm, A, c, hc, hA⟩ := h
  have hA0 := Mild.nonneg hA
  refine ⟨hm.comp (by fun_prop), A * Real.exp (c * |x|), c * |r|, by positivity, fun z =>
    (hA _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add, mul_assoc c, ← abs_mul, ← mul_add]
  gcongr
  exact abs_add_le _ _

variable {l L C : ℝ} {d : ℝ≥0} {f s c : ℝ → ℝ}

lemma log_step (hl : 0 < l) (hf : Lip 1 f) (x : ℝ) {A : ℝ}
    (h : ∫ z, Real.exp (l * (f (x + √d * z) - f x)) ∂(gau 1) ≤ 1 + A) :
    back l d f x ≤ f x + l⁻¹ * A := by
  have hm := (hf.short.exp l).1
  have e : heat d (fun y => Real.exp (l * f y)) x =
      Real.exp (l * f x) * ∫ z, Real.exp (l * (f (x + √d * z) - f x)) ∂(gau 1) := by
    rw [heat_scale d hm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← Real.exp_add]; congr 1; ring
  have hp := heat_exp_pos hf.short l d x
  rw [e] at hp
  have hp' := (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hp
  rw [back, if_neg hl.ne', e, Real.log_mul (Real.exp_pos _).ne' hp'.ne', Real.log_exp, mul_add,
    inv_mul_cancel_left₀ hl.ne']
  have := Real.log_le_sub_one_of_pos hp'
  have := mul_le_mul_of_nonneg_left (this.trans (sub_le_iff_le_add'.2 h)) (inv_nonneg.2 hl.le)
  linarith

lemma heat_disp (hf : Lip 1 f) (d : ℝ≥0) (x : ℝ) :
    ∫ z, (f (x + √d * z) - f x) ∂(gau 1) = heat d f x - f x := by
  rw [heat_scale d hf.short.cont.measurable, integral_sub ((hf.short.mild.scale x _).int 1)
    (integrable_const _)]
  simp

/-- Loss of one step without control. -/
theorem rest_loss (hl : 0 ≤ l) (hL : l ≤ L) (hd : d ≤ 1) (hf : Lip 1 f) (x : ℝ) :
    back l d f x ≤ heat d f x + L * room L * d := by
  have hL0 := hl.trans hL
  have hr := room_nonneg L
  rcases eq_or_ne l 0 with h0 | h0
  · subst h0
    have : 0 ≤ L * room L * (d : ℝ) := by positivity
    simp only [back, if_true]; linarith
  have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm h0)
  have hd1 : √(d : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by exact_mod_cast hd)
  have hr0 := Real.sqrt_nonneg (d : ℝ)
  have hrr : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt (NNReal.coe_nonneg d)
  set r := √(d : ℝ)
  have mX : Mild fun z => f (x + r * z) - f x := (hf.short.mild.scale x r).sub (Mild.const _)
  have mE : Mild fun z => Real.exp (l * (f (x + r * z) - f x)) := by
    have : Lip r fun z => f (x + r * z) - f x := fun a b => by
      have := hf (x + r * a) (x + r * b)
      rw [one_mul, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hr0] at this
      simpa using this
    exact this.short.exp l
  have hX : ∀ z, |f (x + r * z) - f x| ≤ r * |z| := fun z => by
    have := hf (x + r * z) x
    rwa [one_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg hr0] at this
  have key : ∀ z, Real.exp (l * (f (x + r * z) - f x)) ≤
      (1 + l * (f (x + r * z) - f x)) + l * L * d * ((1 + |z|) ^ 4 * Real.exp (L * |z|)) := by
    intro z
    have hz := abs_nonneg z
    have h1 := exp_two (l * (f (x + r * z) - f x))
    have h2 : |l * (f (x + r * z) - f x)| ≤ L * |z| := by
      rw [abs_mul, abs_of_pos hl']
      calc _ ≤ l * (r * |z|) := mul_le_mul_of_nonneg_left (hX z) hl
        _ ≤ l * (1 * |z|) := by gcongr
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hL hz
    have h3 : (l * (f (x + r * z) - f x)) ^ 2 ≤ l * L * d * (1 + |z|) ^ 4 := by
      have a : (f (x + r * z) - f x) ^ 2 ≤ (r * |z|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX z) 2
      have b : |z| ^ 2 ≤ (1 + |z|) ^ 4 := by nlinarith [pow_nonneg hz 3, pow_nonneg hz 4, sq_nonneg z]
      calc _ = l ^ 2 * (f (x + r * z) - f x) ^ 2 := by ring
        _ ≤ l ^ 2 * (r * |z|) ^ 2 := by gcongr
        _ = l * l * (r * r) * |z| ^ 2 := by ring
        _ ≤ l * L * (r * r) * (1 + |z|) ^ 4 := by gcongr
        _ = _ := by rw [hrr]
    have h4 := mul_le_mul h3 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by positivity)
    linarith
  have mr := room_mild L
  have a := integral_mono (mE.int 1)
    ((((Mild.const 1).add ((Mild.const l).mul mX)).add ((Mild.const (l * L * d)).mul mr)).int 1) key
  rw [integral_add (((Mild.const 1).add ((Mild.const l).mul mX)).int 1)
    (((Mild.const (l * L * d)).mul mr).int 1), integral_add (integrable_const _)
    (((Mild.const l).mul mX).int 1), integral_const_mul, integral_const_mul,
    heat_disp hf d x] at a
  simp only [integral_const, probReal_univ, one_smul, add_assoc] at a
  have b := log_step hl' hf x a
  refine b.trans (le_of_eq ?_)
  rw [← room]; field_simp; ring

lemma Fine.lipc (h : Fine f s c) (hC : ∀ x, c x ≤ C) (a b : ℝ) : |s a - s b| ≤ C * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := s) (f' := c) (C := C)
    (s := univ) (x := b) (y := a) (fun z _ => (h.derc z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs, abs_of_nonneg (h.c0 z)]; exact hC z) convex_univ
    (mem_univ _) (mem_univ _)
  simpa using this

/-- A function with increasing slope lies above its tangents. -/
lemma Fine.tangent (h : Fine f s c) (y x : ℝ) : f y + x * s y ≤ f (y + x) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope f s (by linarith : y + x < y)
      (fun z _ => (h.ders z).continuousAt.continuousWithinAt) fun z _ => h.ders z
    rw [eq_div_iff (by linarith)] at e
    have := h.mono hz.2.le
    nlinarith
  · subst hx; simp
  · obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope f s (by linarith : y < y + x)
      (fun z _ => (h.ders z).continuousAt.continuousWithinAt) fun z _ => h.ders z
    rw [eq_div_iff (by linarith)] at e
    have := h.mono hz.1.le
    nlinarith

/-- Constant of the one-step loss. -/
def toll (L C : ℝ) : ℝ := (L * (2 * C + C ^ 2) / 2 + L ^ 2 + L * C) * room L

/-- **One-step loss of the feedback control.** -/
theorem feed_loss (hl : 0 ≤ l) (hL : l ≤ L) (hd : d ≤ 1) (h : Fine f s c) (hC : ∀ x, c x ≤ C)
    (x : ℝ) : back l d f x ≤ heat d f (x + l * d * heat d s x) -
      l * d / 2 * heat d s x ^ 2 + toll L C * (d * √d) := by
  have hf := h.lip
  have hC0 : 0 ≤ C := (h.c0 0).trans (hC 0)
  have hL0 := hl.trans hL
  have hR := room_nonneg L
  have hd1 : √(d : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by exact_mod_cast hd)
  have hr0 := Real.sqrt_nonneg (d : ℝ)
  have hrr : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt (NNReal.coe_nonneg d)
  have hd0 : (0 : ℝ) ≤ d := d.2
  set p := heat d s x with hp
  set r := √(d : ℝ) with hrdef
  have tan : heat d f x + l * d * p * p ≤ heat d f (x + l * d * p) := by
    have := integral_mono ((h.short.mild.int_shift d x).add
      ((h.mild.int_shift d x).const_mul (l * d * p))) (h.short.mild.int_shift d (x + l * d * p))
      fun z => by
        have := h.tangent (x + z) (l * d * p)
        rw [show x + z + l * d * p = x + l * d * p + z by ring] at this
        exact this
    simp only [Pi.add_apply] at this
    rw [integral_add (h.short.mild.int_shift d x) ((h.mild.int_shift d x).const_mul _),
      integral_const_mul] at this
    exact this
  rcases eq_or_ne l 0 with h0 | h0
  · subst h0
    have : 0 ≤ toll L C * (d * r) := by unfold toll; positivity
    simp only [back, if_true]
    linarith
  have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm h0)
  have mX : Mild fun z => f (x + r * z) - f x := (hf.short.mild.scale x r).sub (Mild.const _)
  have mE : Mild fun z => Real.exp (l * (f (x + r * z) - f x)) := by
    have : Lip r fun z => f (x + r * z) - f x := fun a b => by
      have := hf (x + r * a) (x + r * b)
      rw [one_mul, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hr0] at this
      simpa using this
    exact this.short.exp l
  have hX : ∀ z, |f (x + r * z) - f x| ≤ r * |z| := fun z => by
    have := hf (x + r * z) x
    rwa [one_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg hr0] at this
  have mr := room_mild L
  have big : ∀ z : ℝ, 1 ≤ Real.exp (L * |z|) := fun z => Real.one_le_exp (by positivity)
  have key : ∀ z, Real.exp (l * (f (x + r * z) - f x)) ≤
      ((1 + l * (f (x + r * z) - f x)) + l ^ 2 * s x ^ 2 * d / 2 * z ^ 2) +
        l * (d * r) * (L * (2 * C + C ^ 2) / 2 + L ^ 2) *
          ((1 + |z|) ^ 4 * Real.exp (L * |z|)) := by
    intro z
    have hz := abs_nonneg z
    set X := f (x + r * z) - f x
    have h1 := exp_three (l * X)
    have h2 : |l * X| ≤ L * |z| := by
      rw [abs_mul, abs_of_pos hl']
      calc _ ≤ l * (r * |z|) := mul_le_mul_of_nonneg_left (hX z) hl
        _ ≤ l * (1 * |z|) := by gcongr
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hL hz
    have p2 : |z| ^ 3 ≤ (1 + |z|) ^ 4 := by
      nlinarith [pow_nonneg hz 3, pow_nonneg hz 4, sq_nonneg z]
    have p3 : |z| ^ 4 ≤ (1 + |z|) ^ 4 := pow_le_pow_left₀ hz (by linarith) 4
    have h3 : |l * X| ^ 3 ≤ l * L ^ 2 * (d * r) * (1 + |z|) ^ 4 := by
      rw [abs_mul, abs_of_pos hl']
      calc _ ≤ (l * (r * |z|)) ^ 3 := by gcongr; exact hX z
        _ = l * (l * l) * (r * r * r) * |z| ^ 3 := by ring
        _ ≤ l * (L * L) * (r * r * r) * (1 + |z|) ^ 4 := by gcongr
        _ = _ := by rw [hrr]; ring
    have h4 := mul_le_mul h3 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by positivity)
    have t := h.taylor hC x (r * z)
    have h5 : X ^ 2 ≤ s x ^ 2 * d * z ^ 2 + (2 * C + C ^ 2) * (d * r) * (1 + |z|) ^ 4 := by
      set Y := r * z * s x
      have hY : |Y| ≤ r * |z| := by
        rw [show Y = r * z * s x from rfl, abs_mul, abs_mul, abs_of_nonneg hr0]
        exact mul_le_of_le_one_right (by positivity) (h.bdd x)
      have a1 : |X - Y| ≤ C * (d * z ^ 2) := by
        refine t.trans (le_of_eq ?_)
        rw [mul_pow, pow_two r, hrr]
      have a2 : X ^ 2 = Y ^ 2 + 2 * Y * (X - Y) + (X - Y) ^ 2 := by ring
      have a3 : 2 * Y * (X - Y) ≤ 2 * C * (d * r) * |z| ^ 3 := by
        calc _ ≤ |2 * Y * (X - Y)| := le_abs_self _
          _ = 2 * (|Y| * |X - Y|) := by rw [abs_mul, abs_mul]; norm_num; ring
          _ ≤ 2 * (r * |z| * (C * (d * z ^ 2))) := by gcongr
          _ = _ := by rw [← sq_abs z]; ring
      have a4 : (X - Y) ^ 2 ≤ C ^ 2 * (d * r) * |z| ^ 4 := by
        rw [← sq_abs]
        calc _ ≤ (C * (d * z ^ 2)) ^ 2 := by gcongr
          _ = C ^ 2 * (d * (r * r)) * |z| ^ 4 := by rw [hrr, ← sq_abs z]; ring
          _ ≤ C ^ 2 * (d * (r * 1)) * |z| ^ 4 := by gcongr
          _ = _ := by ring
      have a5 : Y ^ 2 = s x ^ 2 * d * z ^ 2 := by
        rw [show Y = r * z * s x from rfl, mul_pow, mul_pow, pow_two r, hrr]; ring
      have a6 : 2 * C * (d * r) * |z| ^ 3 ≤ 2 * C * (d * r) * (1 + |z|) ^ 4 := by gcongr
      have a7 : C ^ 2 * (d * r) * |z| ^ 4 ≤ C ^ 2 * (d * r) * (1 + |z|) ^ 4 := by gcongr
      linarith
    have h6 : (l * X) ^ 2 / 2 ≤ l ^ 2 * s x ^ 2 * d / 2 * z ^ 2 +
        l * (d * r) * (L * (2 * C + C ^ 2) / 2) * ((1 + |z|) ^ 4 * Real.exp (L * |z|)) := by
      have b1 : (1 + |z|) ^ 4 ≤ (1 + |z|) ^ 4 * Real.exp (L * |z|) :=
        le_mul_of_one_le_right (by positivity) (big z)
      calc _ = l * l / 2 * X ^ 2 := by ring
        _ ≤ l * l / 2 * (s x ^ 2 * d * z ^ 2 + (2 * C + C ^ 2) * (d * r) * (1 + |z|) ^ 4) := by
            gcongr
        _ = l ^ 2 * s x ^ 2 * d / 2 * z ^ 2 +
            l * l / 2 * ((2 * C + C ^ 2) * (d * r) * (1 + |z|) ^ 4) := by ring
        _ ≤ l ^ 2 * s x ^ 2 * d / 2 * z ^ 2 + l * L / 2 * ((2 * C + C ^ 2) * (d * r) *
            ((1 + |z|) ^ 4 * Real.exp (L * |z|))) := by gcongr
        _ = _ := by ring
    have e : l * (d * r) * (L * (2 * C + C ^ 2) / 2 + L ^ 2) *
          ((1 + |z|) ^ 4 * Real.exp (L * |z|)) =
        l * (d * r) * (L * (2 * C + C ^ 2) / 2) * ((1 + |z|) ^ 4 * Real.exp (L * |z|)) +
        l * L ^ 2 * (d * r) * (1 + |z|) ^ 4 * Real.exp (L * |z|) := by ring
    rw [e]; linarith
  have m1 : Mild fun z => 1 + l * (f (x + r * z) - f x) := (Mild.const 1).add ((Mild.const l).mul mX)
  have m2 : Mild fun z : ℝ => l ^ 2 * s x ^ 2 * d / 2 * z ^ 2 := (Mild.const _).mul Mild.id.sq
  have m3 := (Mild.const (l * (d * r) * (L * (2 * C + C ^ 2) / 2 + L ^ 2))).mul mr
  have a := integral_mono (mE.int 1) (((m1.add m2).add m3).int 1) key
  have v : ∫ z, z ^ 2 ∂(gau 1) = 1 := by
    have h2 := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h2
    simpa [integral_id_gaussianReal] using h2
  rw [integral_add ((m1.add m2).int 1) (m3.int 1), integral_add (m1.int 1) (m2.int 1),
    integral_add (integrable_const _) (((Mild.const l).mul mX).int 1), integral_const_mul,
    integral_const_mul, integral_const_mul, heat_disp hf d x, v] at a
  simp only [integral_const, probReal_univ, one_smul, add_assoc] at a
  have b := log_step hl' hf x a
  rw [← room] at b
  have q : |s x - p| ≤ C * r * room L := by
    have e1 : p - s x = ∫ z, (s (x + r * z) - s x) ∂(gau 1) := by
      rw [hp, heat_scale d h.mono.measurable, integral_sub ((h.mild.scale x r).int 1)
        (integrable_const _)]; simp; rfl
    rw [abs_sub_comm, e1, room, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (((h.mild.scale x r).sub (Mild.const _)).int 1).abs ((mr.int 1).const_mul _) fun z => ?_)
    have h1 := h.lipc hC (x + r * z) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr0] at h1
    have hz := abs_nonneg z
    have h2 : |z| ≤ (1 + |z|) ^ 4 * Real.exp (L * |z|) := by
      have : |z| ≤ (1 + |z|) ^ 4 := by nlinarith [pow_nonneg hz 3, pow_nonneg hz 4, sq_nonneg z]
      exact this.trans (le_mul_of_one_le_right (by positivity) (big z))
    simp only
    calc _ ≤ C * (r * |z|) := h1
      _ = C * r * |z| := by ring
      _ ≤ _ := by gcongr
  have hpb : |p| ≤ 1 := by
    have := tilt_abs (l := 0) (d := d) h.short h.mild h.bdd x
    simpa [tilt, heat_const] using this
  have q2 : s x ^ 2 ≤ p ^ 2 + 2 * (C * r * room L) := by
    have h1 : s x ^ 2 - p ^ 2 = (s x - p) * (s x + p) := by ring
    have h2 : (s x - p) * (s x + p) ≤ |s x - p| * 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_add_le _ _).trans (by linarith [h.bdd x])
    linarith
  have q3 : l * d / 2 * s x ^ 2 ≤ l * d / 2 * p ^ 2 + L * C * room L * (d * r) := by
    calc _ ≤ l * d / 2 * (p ^ 2 + 2 * (C * r * room L)) := by gcongr
      _ = l * d / 2 * p ^ 2 + l * (C * room L * (d * r)) := by ring
      _ ≤ l * d / 2 * p ^ 2 + L * (C * room L * (d * r)) := by gcongr
      _ = _ := by ring
  have e : l⁻¹ * (l * (heat d f x - f x) + (l ^ 2 * s x ^ 2 * d / 2 * 1 +
      l * (d * r) * (L * (2 * C + C ^ 2) / 2 + L ^ 2) * room L)) =
      heat d f x - f x + l * d / 2 * s x ^ 2 +
        (L * (2 * C + C ^ 2) / 2 + L ^ 2) * room L * (d * r) := by
    field_simp
    ring
  rw [e] at b
  have e2 : toll L C * (d * r) = (L * (2 * C + C ^ 2) / 2 + L ^ 2) * room L * (d * r) +
      L * C * room L * (d * r) := by unfold toll; ring
  rw [e2]
  nlinarith

end GaussianRounds

#print axioms GaussianRounds.rest_loss
#print axioms GaussianRounds.feed_loss
