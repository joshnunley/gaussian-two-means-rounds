import RoundTilt

/-! Slope and curvature of the logarithmic average of a function with increasing slope. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

/-- A function with slope `s` away from the origin, where `s` increases from at least `-1` to at
most `1`. -/
structure Nice (f s : ℝ → ℝ) : Prop where
  lip : Lip 1 f
  mono : Monotone s
  bdd : ∀ x, |s x| ≤ 1
  der : ∀ y, y ≠ 0 → HasDerivAt f (s y) y

lemma Nice.short {f s : ℝ → ℝ} (h : Nice f s) : Short f := h.lip.short

lemma Nice.mild {f s : ℝ → ℝ} (h : Nice f s) : Mild s := .bdd h.mono.measurable h.bdd

/-- The sign, as a real number. -/
def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- The absolute value has the sign as its slope. -/
lemma nice_abs : Nice (fun x => |x|) sgn := by
  refine ⟨lip_abs, fun x y h => ?_, fun x => ?_, fun y hy => ?_⟩
  · unfold sgn; split_ifs <;> linarith
  · unfold sgn; split_ifs <;> simp
  · unfold sgn
    rcases lt_or_gt_of_ne hy with h | h
    · rw [if_neg (not_le.2 h)]
      refine (hasDerivAt_neg y).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with z hz using abs_of_neg hz
    · rw [if_pos h.le]
      refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with z hz using abs_of_pos hz

/-- A function with slope `s` and curvature `c` everywhere. -/
structure Fine (f s c : ℝ → ℝ) : Prop extends Nice f s where
  ders : ∀ y, HasDerivAt f (s y) y
  derc : ∀ y, HasDerivAt s (c y) y
  c0 : ∀ y, 0 ≤ c y
  cb : ∃ C, ∀ y, c y ≤ C
  cm : Continuous c

lemma Fine.mildc {f s c : ℝ → ℝ} (h : Fine f s c) : Mild c := by
  obtain ⟨C, hC⟩ := h.cb
  exact .bdd h.cm.measurable fun x => by rw [abs_of_nonneg (h.c0 x)]; exact hC x

variable {l : ℝ} {d : ℝ≥0} {f s c φ ψ : ℝ → ℝ}

lemma cov_center (hf : Short f) (h1 : Mild φ) (h2 : Mild ψ) (a b x : ℝ) :
    cov l d f φ ψ x = tilt l d f (fun y => (φ y - a) * (ψ y - b)) x -
      (tilt l d f φ x - a) * (tilt l d f ψ x - b) := by
  have e : (fun y => (φ y - a) * (ψ y - b)) =
      fun y => (φ y * ψ y - b * φ y) - (a * ψ y - a * b) := by ext y; ring
  rw [e, tilt_sub hf ((h1.mul h2).sub ((Mild.const b).mul h1))
    (((Mild.const a).mul h2).sub (Mild.const _)), tilt_sub hf (h1.mul h2) ((Mild.const b).mul h1),
    tilt_sub hf ((Mild.const a).mul h2) (Mild.const _), tilt_smul, tilt_smul, tilt_const hf]
  unfold cov; ring

/-- Increasing functions are positively correlated with the position. -/
lemma cov_nonneg (hf : Short f) (h1 : Mild φ) (hm : Monotone φ) (x : ℝ) :
    0 ≤ cov l d f φ (fun y => y) x := by
  rw [cov_center hf h1 Mild.id (φ (tilt l d f (fun y => y) x)) (tilt l d f (fun y => y) x),
    sub_self, mul_zero, sub_zero]
  refine tilt_nonneg (fun y => ?_) x
  rcases le_total y (tilt l d f (fun y => y) x) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hm h)) (sub_nonpos.2 h)
  · exact mul_nonneg (sub_nonneg.2 (hm h)) (sub_nonneg.2 h)

/-- Uniform bound for a displacement under a tilted average. -/
lemma tilt_disp (hf : Lip 1 f) (hl : 0 ≤ l) : ∃ C, 0 ≤ C ∧
    ∀ x, tilt l d f (fun y => |y - x|) x ≤ C := by
  have m1 : Mild fun z : ℝ => Real.exp (l * |z|) := lip_abs.short.exp l
  have m2 : Mild fun z : ℝ => Real.exp (-l * |z|) := lip_abs.short.exp (-l)
  have hp : 0 < ∫ z, Real.exp (-l * |z|) ∂(gau d) := integral_exp_pos (m2.int d)
  have i1 : Integrable (fun z : ℝ => |z| * Real.exp (l * |z|)) (gau d) :=
    (lip_abs.short.mild.mul m1).int d
  refine ⟨(∫ z, |z| * Real.exp (l * |z|) ∂(gau d)) / ∫ z, Real.exp (-l * |z|) ∂(gau d),
    div_nonneg (integral_nonneg fun z => by positivity) hp.le, fun x => ?_⟩
  have key : ∀ z, |f (x + z) - f x| ≤ |z| := fun z => by simpa using hf (x + z) x
  have hx := Real.exp_pos (l * f x)
  have md : Mild fun y : ℝ => |y - x| := by
    simpa [neg_add_eq_sub] using lip_abs.short.mild.shift (-x)
  have a1 : heat d (fun y => |y - x| * Real.exp (l * f y)) x ≤
      Real.exp (l * f x) * ∫ z, |z| * Real.exp (l * |z|) ∂(gau d) := by
    rw [← integral_const_mul]
    refine integral_mono ((md.mul (hf.short.exp l)).int_shift d x) (i1.const_mul _) fun z => ?_
    simp only [add_sub_cancel_left]
    have : Real.exp (l * f (x + z)) ≤ Real.exp (l * f x) * Real.exp (l * |z|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left (abs_le.1 (key z)).2 hl
      linarith
    calc _ ≤ |z| * (Real.exp (l * f x) * Real.exp (l * |z|)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have a2 : Real.exp (l * f x) * ∫ z, Real.exp (-l * |z|) ∂(gau d) ≤
      heat d (fun y => Real.exp (l * f y)) x := by
    rw [← integral_const_mul]
    refine integral_mono ((m2.int d).const_mul _) ((hf.short.exp l).int_shift d x) fun z => ?_
    simp only
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (abs_le.1 (key z)).1 hl
    linarith
  unfold tilt
  rw [div_le_div_iff₀ (heat_exp_pos hf.short l d x) hp]
  have hn : 0 ≤ ∫ z, |z| * Real.exp (l * |z|) ∂(gau d) := integral_nonneg fun z => by positivity
  calc _ ≤ (Real.exp (l * f x) * ∫ z, |z| * Real.exp (l * |z|) ∂(gau d)) *
        ∫ z, Real.exp (-l * |z|) ∂(gau d) := mul_le_mul_of_nonneg_right a1 hp.le
    _ = (∫ z, |z| * Real.exp (l * |z|) ∂(gau d)) *
        (Real.exp (l * f x) * ∫ z, Real.exp (-l * |z|) ∂(gau d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left a2 hn

/-- Slope of a logarithmic average. -/
theorem back_deriv (hd : d ≠ 0) (h : Nice f s) (x : ℝ) :
    HasDerivAt (back l d f) (tilt l d f s x) x := by
  unfold back
  split_ifs with h0
  · subst h0
    have := heat_deriv_in hd (h.lip.tame h.mild h.der) x
    simpa [tilt, heat_const] using this
  · have hp := heat_exp_pos h.short l d x
    have a := ((heat_deriv_in hd (h.lip.tame_exp h.mild h.der l) x).log hp.ne').const_mul l⁻¹
    refine a.congr_deriv ?_
    have e : heat d (fun y => l * s y * Real.exp (l * f y)) x =
        l * heat d (fun y => s y * Real.exp (l * f y)) x := by
      rw [← heat_smul]; congr 1; ext y; ring
    rw [e, tilt, mul_div_assoc, inv_mul_cancel_left₀ h0]

lemma tilt_cont (hd : d ≠ 0) (hf : Short f) (h1 : Mild φ) : Continuous (tilt l d f φ) :=
  continuous_iff_continuousAt.2 fun x => (tilt_deriv hd hf h1 x).continuousAt

/-- A logarithmic average is smooth with bounded curvature. -/
theorem back_fine (hl : 0 ≤ l) (hd : d ≠ 0) (h : Nice f s) :
    Fine (back l d f) (tilt l d f s) fun x => (d : ℝ)⁻¹ * cov l d f s (fun y => y) x := by
  have hc0 : ∀ x, 0 ≤ (d : ℝ)⁻¹ * cov l d f s (fun y => y) x := fun x =>
    mul_nonneg (by positivity) (cov_nonneg h.short h.mild h.mono x)
  refine ⟨⟨back_lip hl d h.lip, ?_, tilt_abs h.short h.mild h.bdd, fun y _ => back_deriv hd h y⟩,
    back_deriv hd h, tilt_deriv hd h.short h.mild, hc0, ?_, ?_⟩
  · exact monotone_of_deriv_nonneg (fun x => (tilt_deriv hd h.short h.mild x).differentiableAt)
      fun x => by rw [(tilt_deriv hd h.short h.mild x).deriv]; exact hc0 x
  · obtain ⟨C, hC0, hC⟩ := tilt_disp (d := d) h.lip hl
    refine ⟨(d : ℝ)⁻¹ * (C + C), fun x => mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
    have md : Mild fun y : ℝ => |y - x| := by
      simpa [neg_add_eq_sub] using lip_abs.short.mild.shift (-x)
    have ms : Mild fun y : ℝ => y - x := Mild.id.sub (Mild.const x)
    rw [cov_center h.short h.mild Mild.id 0 x]
    have b1 : tilt l d f (fun y => (s y - 0) * (y - x)) x ≤ C := by
      refine (tilt_mono h.short ((h.mild.sub (Mild.const 0)).mul ms) md (fun y => ?_) x).trans (hC x)
      rw [sub_zero]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (h.bdd y)
    have b2 : |tilt l d f (fun y => y) x - x| ≤ C := by
      have e : tilt l d f (fun y => y) x - x = tilt l d f (fun y => y - x) x := by
        rw [tilt_sub h.short Mild.id (Mild.const x), tilt_const h.short]
      rw [e, abs_le]
      constructor
      · have := tilt_mono (l := l) (d := d) h.short ((Mild.const (-1)).mul md) ms
          (fun y => by rw [neg_one_mul]; exact neg_abs_le _) x
        rw [tilt_smul] at this
        linarith [hC x]
      · exact (tilt_mono h.short ms md (fun y => le_abs_self _) x).trans (hC x)
    have b3 : -((tilt l d f s x - 0) * (tilt l d f (fun y => y) x - x)) ≤ C := by
      refine (neg_le_abs _).trans ?_
      rw [sub_zero, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (tilt_abs h.short h.mild h.bdd x)).trans b2
    linarith
  · unfold cov
    exact continuous_const.mul ((tilt_cont hd h.short (h.mild.mul Mild.id)).sub
      ((tilt_cont hd h.short h.mild).mul (tilt_cont hd h.short Mild.id)))

lemma Fine.tame (h : Fine f s c) : Tame s c := by
  obtain ⟨C, hC⟩ := h.cb
  have hC0 : 0 ≤ C := (h.c0 0).trans (hC 0)
  refine Lip.tame (L := C) (fun x y => ?_) h.mildc fun y _ => h.derc y
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := s) (f' := c) (C := C)
    (s := univ) (x := y) (y := x) (fun z _ => (h.derc z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs, abs_of_nonneg (h.c0 z)]; exact hC z) convex_univ
    (mem_univ _) (mem_univ _)
  simpa using this

/-- First-order bound with bounded curvature. -/
lemma Fine.taylor {f s c : ℝ → ℝ} (h : Fine f s c) {C : ℝ} (hC : ∀ x, c x ≤ C) (z x : ℝ) :
    |f (z + x) - f z - x * s z| ≤ C * x ^ 2 := by
  have h1 : ∀ a b, |s a - s b| ≤ C * |a - b| := fun a b => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := s) (f' := c) (C := C)
      (s := univ) (x := b) (y := a) (fun z _ => (h.derc z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs, abs_of_nonneg (h.c0 z)]; exact hC z) convex_univ
      (mem_univ _) (mem_univ _)
    simpa using this
  have hC0 : 0 ≤ C := (h.c0 0).trans (hC 0)
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun y => f y - y * s z) (f' := fun y => s y - s z) (C := C * |x|) (s := uIcc z (z + x))
    (x := z) (y := z + x) (fun y _ => by
      have := (h.ders y).sub ((hasDerivAt_id y).mul_const (s z))
      rw [one_mul] at this
      exact this.hasDerivWithinAt)
    (fun y hy => by
      refine (h1 y z).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      have := abs_sub_left_of_mem_uIcc hy
      rwa [add_sub_cancel_left] at this) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at h2
  have e : f (z + x) - (z + x) * s z - (f z - z * s z) = f (z + x) - f z - x * s z := by ring
  rw [e] at h2
  refine h2.trans (le_of_eq ?_)
  rw [mul_assoc, abs_mul_abs_self]; ring

/-- Curvature of a logarithmic average through the next curvature. -/
theorem back_curv (hd : d ≠ 0) (h : Fine f s c) (x : ℝ) :
    (d : ℝ)⁻¹ * cov l d f s (fun y => y) x =
      tilt l d f c x + l * (tilt l d f (fun y => s y ^ 2) x - tilt l d f s x ^ 2) := by
  have := (tilt_deriv (l := l) hd h.short h.mild x).unique
    (tilt_deriv_in (l := l) hd h.lip h.mild h.der h.tame x)
  rw [this, cov]
  simp only [pow_two]

/-- Gaussian integration by parts under the tilted average. -/
theorem tilt_parts (hd : d ≠ 0) (h : Nice f s) {φ' : ℝ → ℝ} (h1 : Tame φ φ') (x : ℝ) :
    d * tilt l d f φ' x = tilt l d f (fun y => φ y * (y - x - l * d * s y)) x := by
  have hd0 := (d_pos hd).ne'
  have ms := h.mild
  have me := h.short.exp l
  have m0 := h1.1
  have a := (heat_deriv hd (m0.mul me) x).unique
    (heat_deriv_in hd (h1.mul (h.lip.tame_exp ms h.der l)) x)
  have e1 : heat d (fun y => φ' y * Real.exp (l * f y) + φ y * (l * s y * Real.exp (l * f y))) x =
      heat d (fun y => φ' y * Real.exp (l * f y)) x +
        l * heat d (fun y => φ y * s y * Real.exp (l * f y)) x := by
    rw [← heat_smul, ← heat_add (h1.2.1.mul me) ((Mild.const l).mul ((m0.mul ms).mul me))]
    congr 1; ext y; ring
  have e2 : heat d (fun y => φ y * (y - x - l * d * s y) * Real.exp (l * f y)) x =
      heat d (fun y => φ y * Real.exp (l * f y) * y) x -
        x * heat d (fun y => φ y * Real.exp (l * f y)) x -
        l * d * heat d (fun y => φ y * s y * Real.exp (l * f y)) x := by
    rw [← heat_smul, ← heat_smul, ← heat_sub ((m0.mul me).mul Mild.id)
      ((Mild.const x).mul (m0.mul me)), ← heat_sub (((m0.mul me).mul Mild.id).sub
      ((Mild.const x).mul (m0.mul me))) ((Mild.const _).mul ((m0.mul ms).mul me))]
    congr 1; ext y; ring
  rw [e1, inv_mul_eq_iff_eq_mul₀ hd0] at a
  unfold tilt
  rw [e2, a, ← mul_div_assoc]
  congr 1; ring

/-- The displacement after removing the drift has variance at most `d`. -/
lemma tilt_noise (hl : 0 ≤ l) (hd : d ≠ 0) (h : Fine f s c) (x : ℝ) :
    tilt l d f (fun y => (y - x - l * d * s y) ^ 2) x ≤ d := by
  have hn : 0 ≤ l * d := mul_nonneg hl d.2
  have t1 : Tame (fun y => y - x) fun _ => 1 :=
    Lip.tame (L := 1) (fun a b => by simp) (Mild.const 1)
      fun y _ => (hasDerivAt_id y).sub_const x
  have t2 : Tame (fun _ : ℝ => -(l * d)) fun _ => 0 :=
    Lip.tame (L := 0) (fun a b => by simp) (Mild.const 0) fun y _ => hasDerivAt_const y _
  have t3 := t2.mul h.tame
  have t4 : Tame (fun y => y - x - l * d * s y) fun y => 1 - l * d * c y := by
    obtain ⟨m, m', der, A, k, hA, hk, b⟩ := t1
    obtain ⟨n, n', der', B, k', hB, hk', b'⟩ := t3
    have e : (fun y => y - x - l * d * s y) = fun y => (y - x) + -(l * d) * s y := by
      ext y; ring
    refine ⟨e ▸ m.add n, (Mild.const 1).sub ((Mild.const _).mul h.mildc), fun y hy => ?_, ?_⟩
    · exact ((hasDerivAt_id y).sub_const x).sub ((h.derc y).const_mul _)
    · refine ⟨A + B, k + k', by positivity, by positivity, fun y z => ?_⟩
      have q : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
          Real.exp (u * (|y| + |z|)) ≤ Real.exp ((u + v) * (|y| + |z|)) := fun u v _ hv =>
        Real.exp_le_exp.2 (by rw [add_mul]; exact le_add_of_nonneg_right (by positivity))
      have q1 := q k k' hk hk'
      have q2 := q k' k hk' hk
      rw [add_comm k' k] at q2
      have e : y - x - l * d * s y - (z - x - l * d * s z) =
          (y - x - (z - x)) + (-(l * d) * s y - -(l * d) * s z) := by ring
      rw [e, add_mul, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ((b y z).trans ?_) ((b' y z).trans ?_))
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q1 hA) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q2 hB) (abs_nonneg _)
  have a := tilt_parts (l := l) hd h.toNice t4 x
  have e : (fun y => (y - x - l * d * s y) ^ 2) =
      fun y => (y - x - l * d * s y) * (y - x - l * d * s y) := by ext y; ring
  rw [e, ← a]
  have b := tilt_mono (l := l) (d := d) h.short t4.2.1 (Mild.const 1)
    (fun y => by have := mul_nonneg hn (h.c0 y); linarith) x
  rw [tilt_const h.short] at b
  exact mul_le_of_le_one_right d.2 b

/-- The average of the next curvature is paid for by the growth of the squared slope. -/
theorem curv_step (hl : 0 ≤ l) (hd : d ≠ 0) (h : Fine f s c) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    d * tilt l d f c x ≤
      r / 2 * (tilt l d f (fun y => s y ^ 2) x - tilt l d f s x ^ 2) + d / (2 * r) := by
  have ms := h.mild
  set p := tilt l d f s x
  have t : Tame (fun y => s y - p) c := by
    obtain ⟨_, m', der, A, k, hA, hk, b⟩ := h.tame
    exact ⟨ms.sub (Mild.const p), m', fun y hy => (der y hy).sub_const p, A, k, hA, hk,
      fun y z => by simpa using b y z⟩
  have a := tilt_parts (l := l) hd h.toNice t x
  rw [a]
  have mn : Mild fun y => y - x - l * d * s y :=
    (Mild.id.sub (Mild.const x)).sub ((Mild.const _).mul ms)
  have m1 : Mild fun y => r / 2 * (s y - p) ^ 2 :=
    (Mild.const _).mul (ms.sub (Mild.const p)).sq
  have m2 : Mild fun y => 1 / (2 * r) * (y - x - l * d * s y) ^ 2 := (Mild.const _).mul mn.sq
  have b := tilt_mono (l := l) (d := d) h.short ((ms.sub (Mild.const p)).mul mn) (m1.add m2)
    (fun y => by
      have := sq_nonneg (r * (s y - p) - (y - x - l * d * s y))
      have e : r / 2 * (s y - p) ^ 2 + 1 / (2 * r) * (y - x - l * d * s y) ^ 2 -
          (s y - p) * (y - x - l * d * s y) =
          (r * (s y - p) - (y - x - l * d * s y)) ^ 2 / (2 * r) := by field_simp; ring
      have : 0 ≤ (r * (s y - p) - (y - x - l * d * s y)) ^ 2 / (2 * r) := by positivity
      linarith) x
  rw [tilt_add h.short m1 m2, tilt_smul, tilt_smul] at b
  refine b.trans ?_
  have v : tilt l d f (fun y => (s y - p) ^ 2) x = tilt l d f (fun y => s y ^ 2) x - p ^ 2 := by
    have e : (fun y => (s y - p) ^ 2) = fun y => s y ^ 2 - (2 * p * s y - p ^ 2) := by ext y; ring
    rw [e, tilt_sub h.short ms.sq (((Mild.const _).mul ms).sub (Mild.const _)),
      tilt_sub h.short ((Mild.const _).mul ms) (Mild.const _), tilt_smul, tilt_const h.short]
    simp only [← show p = tilt l d f s x from rfl]
    ring
  rw [v]
  have := mul_le_mul_of_nonneg_left (tilt_noise hl hd h x) (by positivity : 0 ≤ 1 / (2 * r))
  have e : 1 / (2 * r) * (d : ℝ) = d / (2 * r) := by ring
  linarith

end GaussianRounds

#print axioms GaussianRounds.back_fine
#print axioms GaussianRounds.back_curv
#print axioms GaussianRounds.curv_step
