import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Gaussian averages of functions of linear growth, and logarithmic averages. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace GaussianRounds

/-- The centered Gaussian law of variance `d`. -/
abbrev gau (d : ℝ≥0) : Measure ℝ := gaussianReal 0 d

lemma int_exp_abs (d : ℝ≥0) (c : ℝ) : Integrable (fun z : ℝ => Real.exp (c * |z|)) (gau d) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := d) c
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := d) (-c)
  refine (h1.add h2).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_pos (-c * z)]
  · have : c * -z = -c * z := by ring
    rw [this]; linarith [Real.exp_pos (c * z)]

/-- Growth at most exponential, with continuity. -/
def Mild (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ A c, 0 ≤ c ∧ ∀ x, |f x| ≤ A * Real.exp (c * |x|)

lemma Mild.nonneg {f : ℝ → ℝ} {A c : ℝ} (h : ∀ x, |f x| ≤ A * Real.exp (c * |x|)) : 0 ≤ A := by
  have := (abs_nonneg _).trans (h 0)
  simpa using this

lemma Mild.shift {f : ℝ → ℝ} (h : Mild f) (x : ℝ) : Mild fun z => f (x + z) := by
  obtain ⟨hm, A, c, hc, hA⟩ := h
  have hA0 := Mild.nonneg hA
  refine ⟨hm.comp (by fun_prop), A * Real.exp (c * |x|), c, hc, fun z => (hA _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add, ← mul_add]
  gcongr
  exact abs_add_le _ _

lemma Mild.int {f : ℝ → ℝ} (h : Mild f) (d : ℝ≥0) : Integrable f (gau d) := by
  obtain ⟨hm, A, c, _, hA⟩ := h
  exact ((int_exp_abs d c).const_mul A).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hA)

lemma Mild.int_shift {f : ℝ → ℝ} (h : Mild f) (d : ℝ≥0) (x : ℝ) :
    Integrable (fun z => f (x + z)) (gau d) := (h.shift x).int d

lemma Mild.mul {f g : ℝ → ℝ} (hf : Mild f) (hg : Mild g) : Mild fun x => f x * g x := by
  obtain ⟨hm, A, c, hc, hA⟩ := hf
  obtain ⟨gm, A', c', hc', hA'⟩ := hg
  refine ⟨hm.mul gm, A * A', c + c', by positivity, fun x => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add]
  calc |f x| * |g x| ≤ (A * Real.exp (c * |x|)) * (A' * Real.exp (c' * |x|)) :=
        mul_le_mul (hA x) (hA' x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))
    _ = _ := by ring

lemma Mild.add {f g : ℝ → ℝ} (hf : Mild f) (hg : Mild g) : Mild fun x => f x + g x := by
  obtain ⟨hm, A, c, hc, hA⟩ := hf
  obtain ⟨gm, A', c', hc', hA'⟩ := hg
  have h1 := Mild.nonneg hA
  have h2 := Mild.nonneg hA'
  refine ⟨hm.add gm, A + A', c + c', by positivity, fun x => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  have e1 : Real.exp (c * |x|) ≤ Real.exp ((c + c') * |x|) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc' (abs_nonneg x)])
  have e2 : Real.exp (c' * |x|) ≤ Real.exp ((c + c') * |x|) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc (abs_nonneg x)])
  exact add_le_add ((hA x).trans (mul_le_mul_of_nonneg_left e1 h1))
    ((hA' x).trans (mul_le_mul_of_nonneg_left e2 h2))

lemma Mild.const (a : ℝ) : Mild fun _ => a :=
  ⟨measurable_const, |a|, 0, le_rfl, fun x => by simp⟩

lemma Mild.of_le {f : ℝ → ℝ} (hm : Measurable f) {A c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, |f x| ≤ A * Real.exp (c * |x|)) : Mild f := ⟨hm, A, c, hc, h⟩

lemma Mild.bdd {f : ℝ → ℝ} (hm : Measurable f) {A : ℝ} (h : ∀ x, |f x| ≤ A) : Mild f :=
  ⟨hm, A, 0, le_rfl, fun x => by simpa using h x⟩

lemma Mild.id : Mild fun x => x :=
  ⟨measurable_id, 1, 1, by norm_num, fun x => by
    rw [one_mul, one_mul]; linarith [Real.add_one_le_exp |x|]⟩

lemma Mild.neg {f : ℝ → ℝ} (h : Mild f) : Mild fun x => -f x := by
  simpa using (Mild.const (-1)).mul h

lemma Mild.sub {f g : ℝ → ℝ} (hf : Mild f) (hg : Mild g) : Mild fun x => f x - g x := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Mild.sq {f : ℝ → ℝ} (h : Mild f) : Mild fun x => f x ^ 2 := by
  simpa [pow_two] using h.mul h

/-- Real functions with Lipschitz constant `L`. -/
def Lip (L : ℝ) (f : ℝ → ℝ) : Prop := ∀ x y, |f x - f y| ≤ L * |x - y|

/-- Real Lipschitz functions. -/
def Short (f : ℝ → ℝ) : Prop := ∃ L, 0 ≤ L ∧ Lip L f

lemma Lip.short {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) : Short f := by
  refine ⟨L, ?_, h⟩
  have := (abs_nonneg _).trans (h 1 0)
  simpa using this

lemma Short.cont {f : ℝ → ℝ} (h : Short f) : Continuous f := by
  obtain ⟨L, h0, h⟩ := h
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, h0⟩) fun x y => by
    rw [Real.dist_eq, Real.dist_eq]; exact h x y).continuous

lemma Lip.growth {L : ℝ} {f : ℝ → ℝ} (h : Lip L f) (x : ℝ) : |f x| ≤ |f 0| + L * |x| := by
  have h1 := h x 0
  have h2 := abs_add_le (f x - f 0) (f 0)
  simp only [sub_add_cancel, sub_zero] at h1 h2
  linarith

lemma Short.mild {f : ℝ → ℝ} (h : Short f) : Mild f := by
  have hc := h.cont
  obtain ⟨L, h0, h⟩ := h
  refine ⟨hc.measurable, |f 0| + L, 1, by norm_num, fun x => (h.growth x).trans ?_⟩
  have h1 := Real.add_one_le_exp |x|
  have h2 := abs_nonneg x
  have h3 := abs_nonneg (f 0)
  rw [one_mul]
  nlinarith [mul_nonneg h3 h2, mul_nonneg h0 h2]

lemma Short.exp {f : ℝ → ℝ} (h : Short f) (l : ℝ) : Mild fun x => Real.exp (l * f x) := by
  have hc := h.cont
  obtain ⟨L, h0, h⟩ := h
  refine ⟨by fun_prop, Real.exp (|l| * |f 0|), |l| * L, by positivity, fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, mul_assoc, ← mul_add]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.growth x) (abs_nonneg _)

lemma lip_abs : Lip 1 fun x => |x| := fun x y => by
  rw [one_mul]; exact abs_abs_sub_abs_le_abs_sub x y

/-- Average after an independent Gaussian step of variance `d`. -/
def heat (d : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, f (x + z) ∂(gau d)

/-- Logarithmic average of weight `l`, the value one step earlier. -/
def back (l : ℝ) (d : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if l = 0 then heat d f x else l⁻¹ * Real.log (heat d (fun y => Real.exp (l * f y)) x)

lemma heat_const (d : ℝ≥0) (a x : ℝ) : heat d (fun _ => a) x = a := by simp [heat]

lemma heat_mono {d : ℝ≥0} {f g : ℝ → ℝ} (hf : Mild f) (hg : Mild g) (h : ∀ x, f x ≤ g x)
    (x : ℝ) : heat d f x ≤ heat d g x :=
  integral_mono (hf.int_shift d x) (hg.int_shift d x) fun _ => h _

lemma heat_exp_pos {f : ℝ → ℝ} (h : Short f) (l : ℝ) (d : ℝ≥0) (x : ℝ) :
    0 < heat d (fun y => Real.exp (l * f y)) x :=
  integral_exp_pos ((h.exp l).int_shift d x)

/-- A shift of the Gaussian law is a change of density. -/
lemma shift_density (d : ℝ≥0) (t : ℝ) {F : ℝ → ℝ} :
    ∫ z, F (z + d * t) * Real.exp (-(t * z) - d * t ^ 2 / 2) ∂(gau d) = ∫ z, F z ∂(gau d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [gau, gaussianReal_zero_var]
  · have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    rw [integral_gaussianReal_eq_integral_smul hd, integral_gaussianReal_eq_integral_smul hd,
      ← integral_add_right_eq_self (fun z => gaussianPDFReal 0 d z • F z) ((d : ℝ) * t)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero]
    have : Real.exp (-(z + d * t) ^ 2 / (2 * d)) =
        Real.exp (-z ^ 2 / (2 * d)) * Real.exp (-(t * z) - d * t ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [this]; ring

/-- A controlled average is at most the logarithmic average plus the cost of the control. -/
theorem steer_le {f : ℝ → ℝ} (h : Short f) {l : ℝ} (hl : 0 ≤ l) (d : ℝ≥0) (x w : ℝ) :
    heat d f (x + l * d * w) ≤ back l d f x + l * d * w ^ 2 / 2 := by
  unfold back
  split_ifs with h0
  · subst h0; simp
  have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm h0)
  have h1 := shift_density d (l * w) (F := fun z => Real.exp (l * f (x + z)))
  have e : ∀ z, Real.exp (l * f (x + (z + d * (l * w)))) *
      Real.exp (-(l * w * z) - d * (l * w) ^ 2 / 2) =
      Real.exp (l * f (x + l * d * w + z) + (-(l * w * z) - d * (l * w) ^ 2 / 2)) := by
    intro z; rw [← Real.exp_add]; congr 4; ring
  simp only [e] at h1
  have m1 : Mild fun z => f (x + l * d * w + z) := h.mild.shift _
  have m2 : Mild fun z => l * f (x + l * d * w + z) + (-(l * w * z) - d * (l * w) ^ 2 / 2) :=
    ((Mild.const l).mul m1).add ((((Mild.const (l * w)).mul Mild.id).neg).sub (Mild.const _))
  have i2 : Integrable (fun z => Real.exp (l * f (x + l * d * w + z) +
      (-(l * w * z) - d * (l * w) ^ 2 / 2))) (gau d) := by
    by_contra hn
    rw [integral_undef hn] at h1
    exact (heat_exp_pos h l d x).ne h1
  have h2 := convexOn_exp.map_integral_le (μ := gau d) Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ => mem_univ _) (m2.int d) i2
  rw [h1] at h2
  have h3 : ∫ z, (l * f (x + l * d * w + z) + (-(l * w * z) - d * (l * w) ^ 2 / 2)) ∂(gau d) =
      l * heat d f (x + l * d * w) - d * (l * w) ^ 2 / 2 := by
    rw [integral_add (((Mild.const l).mul m1).int d)
      ((((Mild.const (l * w)).mul Mild.id).neg.sub (Mild.const _)).int d),
      integral_sub (((Mild.const (l * w)).mul Mild.id).neg.int d) (integrable_const _),
      integral_const_mul, integral_neg, integral_const_mul, integral_id_gaussianReal]
    simp [heat]; ring
  rw [h3] at h2
  have h4 := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_exp] at h4
  change _ ≤ Real.log (heat d (fun y => Real.exp (l * f y)) x) at h4
  have h5 : heat d f (x + l * d * w) - l * d * w ^ 2 / 2 ≤
      l⁻¹ * Real.log (heat d (fun y => Real.exp (l * f y)) x) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hl']; linarith
  linarith

lemma heat_lip {f : ℝ → ℝ} {L : ℝ} (h : Lip L f) (d : ℝ≥0) : Lip L (heat d f) := by
  intro x y
  have h1 := h.short.mild.int_shift d x
  have h2 := h.short.mild.int_shift d y
  rw [heat, heat, ← integral_sub h1 h2]
  refine (abs_integral_le_integral_abs).trans ?_
  calc _ ≤ ∫ _, L * |x - y| ∂(gau d) :=
        integral_mono (h1.sub h2).abs (integrable_const _) fun z => by
          simpa using h (x + z) (y + z)
    _ = _ := by simp

lemma back_mono {l : ℝ} (hl : 0 ≤ l) (d : ℝ≥0) {f g : ℝ → ℝ} (hf : Short f) (hg : Short g) {c : ℝ}
    {x y : ℝ} (h : ∀ z, f (x + z) ≤ g (y + z) + c) : back l d f x ≤ back l d g y + c := by
  unfold back
  split_ifs with h0
  · have := integral_mono (hf.mild.int_shift d x)
      ((hg.mild.int_shift d y).add (integrable_const c)) h
    simp only [Pi.add_apply] at this
    rw [integral_add (hg.mild.int_shift d y) (integrable_const c)] at this
    simpa [heat] using this
  · have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm h0)
    have e : heat d (fun y => Real.exp (l * f y)) x ≤
        Real.exp (l * c) * heat d (fun y => Real.exp (l * g y)) y := by
      rw [heat, heat, ← integral_const_mul]
      refine integral_mono ((hf.exp l).int_shift d x) (((hg.exp l).int_shift d y).const_mul _)
        fun z => ?_
      simp only
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (h z) hl])
    have h1 := Real.log_le_log (heat_exp_pos hf l d x) e
    rw [Real.log_mul (Real.exp_pos _).ne' (heat_exp_pos hg l d y).ne', Real.log_exp] at h1
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_add' _ _ _ hl'.ne',
      div_le_div_iff_of_pos_right hl']
    linarith

lemma back_lip {l : ℝ} (hl : 0 ≤ l) (d : ℝ≥0) {f : ℝ → ℝ} {L : ℝ} (h : Lip L f) :
    Lip L (back l d f) := by
  have key : ∀ x y, back l d f x ≤ back l d f y + L * |x - y| := fun x y =>
    back_mono hl d h.short h.short fun z => by
      have := (abs_le.1 (h (x + z) (y + z))).2
      simp only [add_sub_add_right_eq_sub] at this
      linarith
  intro x y
  have h1 := key x y
  have h2 := key y x
  rw [abs_sub_comm] at h2
  rw [abs_le]; constructor <;> linarith

lemma back_short {l : ℝ} (hl : 0 ≤ l) (d : ℝ≥0) {f : ℝ → ℝ} (h : Short f) :
    Short (back l d f) := by
  obtain ⟨L, h0, h⟩ := h
  exact ⟨L, h0, back_lip hl d h⟩

lemma back_even {l : ℝ} {d : ℝ≥0} {f : ℝ → ℝ} (h : ∀ x, f (-x) = f x) (x : ℝ) :
    back l d f (-x) = back l d f x := by
  have key : ∀ F : ℝ → ℝ, (∀ x, F (-x) = F x) → heat d F (-x) = heat d F x := by
    intro F hF
    have h1 : (gau d).map (fun z => -z) = gau d := by
      simp [gau, gaussianReal_map_neg]
    have h2 : ∫ z, F (x + z) ∂((gau d).map fun z => -z) = ∫ z, F (x + -z) ∂(gau d) :=
      (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := gau d) (fun z => F (x + z))
    rw [h1] at h2
    rw [heat, heat, h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [← hF]; congr 1; ring
  unfold back
  split_ifs
  · exact key f h
  · rw [key _ fun y => by rw [h]]

end GaussianRounds

#print axioms GaussianRounds.steer_le
