import RoundSoft
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Densities of the forward motion. Gaussian averages preserve log-concavity of an even density,
and monotonicity on the right of the quotient of its second derivative by the density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

/-- Gaussian decay. -/
def Thin (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ C β, 0 ≤ C ∧ 0 < β ∧ ∀ x, |f x| ≤ C * Real.exp (-β * x ^ 2)

variable {f g : ℝ → ℝ}

lemma Thin.weak {C β γ : ℝ} (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C * Real.exp (-β * x ^ 2)) (hγ : γ ≤ β)
    (x : ℝ) : |f x| ≤ C * Real.exp (-γ * x ^ 2) :=
  (h x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])) hC)

lemma Thin.mul (hf : Thin f) (hg : Mild g) : Thin fun x => f x * g x := by
  obtain ⟨m, C, β, hC, hβ, h⟩ := hf
  obtain ⟨n, A, c, hc, hA⟩ := hg
  have hA0 := Mild.nonneg hA
  refine ⟨m.mul n, C * A * Real.exp (c ^ 2 / (2 * β)), β / 2, by positivity, by positivity,
    fun x => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (h x) (hA x) (abs_nonneg _) (by positivity)).trans ?_
  have e : C * Real.exp (-β * x ^ 2) * (A * Real.exp (c * |x|)) =
      C * A * Real.exp (-β * x ^ 2 + c * |x|) := by rw [Real.exp_add]; ring
  rw [e, mul_assoc (C * A), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have k : 0 ≤ (β * |x| - c) ^ 2 / (2 * β) := by positivity
  have k2 : (β * |x| - c) ^ 2 / (2 * β) = β / 2 * x ^ 2 - c * |x| + c ^ 2 / (2 * β) := by
    rw [← sq_abs x]; field_simp; ring
  linarith

lemma Thin.int (hf : Thin f) : Integrable f := by
  obtain ⟨m, C, β, hC, hβ, h⟩ := hf
  exact ((integrable_exp_neg_mul_sq hβ).const_mul C).mono' m.aestronglyMeasurable
    (Eventually.of_forall h)

lemma Thin.mild (hf : Thin f) : Mild f := by
  obtain ⟨m, C, β, hC, hβ, h⟩ := hf
  refine .bdd (A := C) m fun x => (h x).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_))
  nlinarith [sq_nonneg x]

lemma Thin.add (hf : Thin f) (hg : Thin g) : Thin fun x => f x + g x := by
  obtain ⟨m, C, β, hC, hβ, h⟩ := hf
  obtain ⟨n, D, γ, hD, hγ, k⟩ := hg
  refine ⟨m.add n, C + D, min β γ, by positivity, lt_min hβ hγ, fun x => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (Thin.weak hC h (min_le_left _ _) x) (Thin.weak hD k (min_le_right _ _) x)

lemma int_exp_sq : Integrable (fun z : ℝ => Real.exp (z ^ 2 / 4)) (gau 1) := by
  rw [gau, gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    ((√(2 * Real.pi * (1 : ℝ≥0)))⁻¹)).congr (Eventually.of_forall fun z => ?_)
  simp only [toReal_gaussianPDF, gaussianPDFReal_def, smul_eq_mul, sub_zero]
  have e : Real.exp (-z ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * Real.exp (z ^ 2 / 4) =
      Real.exp (-(1 / 4) * z ^ 2) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [← e]; ring

/-- Gaussian decay is preserved, uniformly for bounded variances. -/
lemma Thin.heat_le (hf : Thin f) (D : ℝ≥0) : ∃ C β, 0 ≤ C ∧ 0 < β ∧ ∀ d ≤ D, ∀ x,
    |heat d f x| ≤ C * Real.exp (-β * x ^ 2) := by
  have mf := hf.mild
  obtain ⟨m, C, β, hC, hβ, h⟩ := hf
  set γ := min β (1 / (4 * ((D : ℝ) + 1)))
  have γ0 : 0 < γ := lt_min hβ (by positivity)
  have h' := Thin.weak hC h (min_le_left β (1 / (4 * ((D : ℝ) + 1))))
  refine ⟨C * ∫ z, Real.exp (z ^ 2 / 4) ∂(gau 1), γ / 2,
    mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le), by positivity, fun d hd x => ?_⟩
  rw [heat_scale d m]
  refine abs_integral_le_integral_abs.trans ?_
  rw [mul_right_comm, ← integral_const_mul]
  refine integral_mono ((mf.scale x (√d)).int 1).abs (int_exp_sq.const_mul _) fun z => ?_
  refine (h' _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have s2 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt d.2
  have k1 : x ^ 2 ≤ 2 * (x + √(d : ℝ) * z) ^ 2 + 2 * (√(d : ℝ) ^ 2 * z ^ 2) := by
    nlinarith [sq_nonneg (x + 2 * (√(d : ℝ) * z))]
  rw [s2] at k1
  have k2 : γ * d ≤ 1 / 4 := by
    have a1 : γ ≤ 1 / (4 * ((D : ℝ) + 1)) := min_le_right _ _
    have a2 : (d : ℝ) ≤ D := by exact_mod_cast hd
    rw [le_div_iff₀ (by positivity)] at a1
    nlinarith [mul_le_mul_of_nonneg_left a2 γ0.le]
  have k3 := mul_le_mul_of_nonneg_right k2 (sq_nonneg z)
  have k4 := mul_le_mul_of_nonneg_left k1 γ0.le
  nlinarith

lemma Thin.heat (hf : Thin f) (d : ℝ≥0) : Thin (heat d f) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rwa [heat_none]
  obtain ⟨C, β, hC, hβ, h⟩ := hf.heat_le d
  exact ⟨(heat_cont hd hf.mild).measurable, C, β, hC, hβ, h d le_rfl⟩

/-- Gaussian averages are symmetric. -/
theorem heat_symm (hf : Thin f) (hg : Mild g) (d : ℝ≥0) :
    ∫ x, f x * heat d g x = ∫ x, heat d f x * g x := by
  set F : ℝ × ℝ → ℝ := fun q => f (q.2 - q.1) * g q.2
  have mp : MeasurePreserving (fun q : ℝ × ℝ => (q.1, q.1 + q.2)) ((gau d).prod volume)
      ((gau d).prod volume) := measurePreserving_prod_add (gau d) volume
  have mF : Measurable F := (hf.1.comp (measurable_snd.sub measurable_fst)).mul
    (hg.1.comp measurable_snd)
  have eF : F ∘ (fun q : ℝ × ℝ => (q.1, q.1 + q.2)) = fun q => f q.2 * g (q.2 + q.1) := by
    ext q; simp only [F, Function.comp]; rw [add_sub_cancel_left, add_comm]
  have i1 : Integrable (fun q : ℝ × ℝ => f q.2 * g (q.2 + q.1)) ((gau d).prod volume) := by
    obtain ⟨n, A, c, hc, hA⟩ := id hg
    have hA0 := Mild.nonneg hA
    have t : Thin fun x => f x * Real.exp (c * |x|) := hf.mul (lip_abs.short.exp c)
    refine ((int_exp_abs d c).mul_prod (t.int.abs.const_mul A)).mono' ?_
      (Eventually.of_forall fun q => ?_)
    · rw [← eF]; exact (mF.comp mp.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have : |g (q.2 + q.1)| ≤ A * (Real.exp (c * |q.2|) * Real.exp (c * |q.1|)) := by
        refine (hA _).trans ?_
        rw [← Real.exp_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (abs_add_le _ _) hc)) hA0
      nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg (f q.2))]
  have i2 : Integrable F ((gau d).prod volume) := by
    rw [← mp.integrable_comp mF.aestronglyMeasurable, eF]; exact i1
  have e1 : ∫ q, F q ∂((gau d).prod volume) = ∫ q, f q.2 * g (q.2 + q.1) ∂((gau d).prod volume) := by
    have := mp.integral_comp' (f := MeasurableEquiv.shearAddRight ℝ) F
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    exact congrFun eF q
  rw [integral_prod_symm _ i2, integral_prod_symm _ i1] at e1
  have e2 : ∫ x, f x * heat d g x = ∫ x, ∫ z, f x * g (x + z) ∂(gau d) :=
    integral_congr_ae (Eventually.of_forall fun x => (integral_const_mul _ _).symm)
  rw [e2, ← e1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∫ z, f (x - z) * g x ∂(gau d) = _
  rw [integral_mul_const]
  congr 1
  have h1 : (gau d).map (fun z => -z) = gau d := by simp [gau, gaussianReal_map_neg]
  have h2 : ∫ z, f (x + z) ∂((gau d).map fun z => -z) = ∫ z, f (x + -z) ∂(gau d) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := gau d) (fun z => f (x + z))
  rw [h1] at h2
  rw [GaussianRounds.heat, h2]
  simp only [sub_eq_add_neg]

/-- Composition with a totally positive kernel. Here `a` and `c` are the kernel at two ordered
points. -/
lemma compose {μ : Measure ℝ} [SFinite μ] {S : Set ℝ} {a c : ℝ → ℝ} (hS : ∀ᵐ y ∂μ, y ∈ S)
    (i1 : Integrable (fun y => f y * a y) μ) (i2 : Integrable (fun y => g y * c y) μ)
    (i3 : Integrable (fun y => f y * c y) μ) (i4 : Integrable (fun y => g y * a y) μ)
    (h : ∀ y ∈ S, ∀ w ∈ S, y ≤ w → f w * g y ≤ f y * g w)
    (k : ∀ y ∈ S, ∀ w ∈ S, y ≤ w → a w * c y ≤ a y * c w) :
    (∫ y, f y * c y ∂μ) * ∫ y, g y * a y ∂μ ≤ (∫ y, f y * a y ∂μ) * ∫ y, g y * c y ∂μ := by
  have e1 := integral_prod_mul (μ := μ) (ν := μ) (fun y => f y * a y) (fun y => g y * c y)
  have e2 := integral_prod_mul (μ := μ) (ν := μ) (fun y => f y * c y) (fun y => g y * a y)
  have e3 := integral_prod_mul (μ := μ) (ν := μ) (fun y => g y * c y) (fun y => f y * a y)
  have e4 := integral_prod_mul (μ := μ) (ν := μ) (fun y => g y * a y) (fun y => f y * c y)
  have j1 := i1.mul_prod i2
  have j2 := i3.mul_prod i4
  have j3 := i2.mul_prod i1
  have j4 := i4.mul_prod i3
  have key : 0 ≤ ∫ q : ℝ × ℝ, (f q.1 * a q.1 * (g q.2 * c q.2) + g q.1 * c q.1 * (f q.2 * a q.2)) -
      (f q.1 * c q.1 * (g q.2 * a q.2) + g q.1 * a q.1 * (f q.2 * c q.2)) ∂(μ.prod μ) := by
    refine integral_nonneg_of_ae ?_
    have h1 : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae hS
    have h2 : ∀ᵐ q ∂(μ.prod μ), q.2 ∈ S := Measure.quasiMeasurePreserving_snd.ae hS
    filter_upwards [h1, h2] with q q1 q2
    have e : (f q.1 * a q.1 * (g q.2 * c q.2) + g q.1 * c q.1 * (f q.2 * a q.2)) -
        (f q.1 * c q.1 * (g q.2 * a q.2) + g q.1 * a q.1 * (f q.2 * c q.2)) =
        (f q.1 * g q.2 - f q.2 * g q.1) * (a q.1 * c q.2 - a q.2 * c q.1) := by ring
    change 0 ≤ (f q.1 * a q.1 * (g q.2 * c q.2) + g q.1 * c q.1 * (f q.2 * a q.2)) -
        (f q.1 * c q.1 * (g q.2 * a q.2) + g q.1 * a q.1 * (f q.2 * c q.2))
    rw [e]
    rcases le_total q.1 q.2 with o | o
    · exact mul_nonneg (by linarith [h _ q1 _ q2 o]) (by linarith [k _ q1 _ q2 o])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h _ q2 _ q1 o]) (by linarith [k _ q2 _ q1 o])
  have s1 : Integrable (fun q : ℝ × ℝ => f q.1 * a q.1 * (g q.2 * c q.2) +
      g q.1 * c q.1 * (f q.2 * a q.2)) (μ.prod μ) := j1.add j3
  have s2 : Integrable (fun q : ℝ × ℝ => f q.1 * c q.1 * (g q.2 * a q.2) +
      g q.1 * a q.1 * (f q.2 * c q.2)) (μ.prod μ) := j2.add j4
  rw [integral_sub s1 s2, integral_add j1 j3, integral_add j2 j4, e1, e2, e3, e4] at key
  linarith

/-- The Gaussian kernel. -/
lemma heat_kernel {d : ℝ≥0} (hd : d ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    heat d f x = ∫ y, f y * gaussianPDFReal x d y := by
  rw [heat, integral_gaussianReal_eq_integral_smul hd,
    ← integral_sub_right_eq_self (fun z => gaussianPDFReal 0 d z • f (x + z)) x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero, add_sub_cancel]
  ring

lemma kernel_int {d : ℝ≥0} (hd : d ≠ 0) (hf : Mild f) (x : ℝ) :
    Integrable fun y => f y * gaussianPDFReal x d y := by
  have h1 := hf.int_shift d x
  rw [gau, gaussianReal_of_var_ne_zero _ hd,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h1
  refine (h1.comp_sub_right x).congr (Eventually.of_forall fun y => ?_)
  simp only [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_def, sub_zero, add_sub_cancel]
  ring

lemma kernel_tp {d : ℝ≥0} {x x' y w : ℝ} (hx : x ≤ x') (hy : y ≤ w) :
    gaussianPDFReal x d w * gaussianPDFReal x' d y ≤
      gaussianPDFReal x d y * gaussianPDFReal x' d w := by
  simp only [gaussianPDFReal_def]
  have e : ∀ a b c : ℝ, c * Real.exp a * (c * Real.exp b) = c ^ 2 * Real.exp (a + b) := fun a b c => by
    rw [Real.exp_add]; ring
  rw [e, e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]

/-- The order of quotients is preserved. -/
lemma heat_tp (hf : Mild f) (hg : Mild g) (h : ∀ y w, y ≤ w → f w * g y ≤ f y * g w) (d : ℝ≥0)
    {x x' : ℝ} (hx : x ≤ x') : heat d f x' * heat d g x ≤ heat d f x * heat d g x' := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa only [heat_none] using h x x' hx
  simp only [heat_kernel hd]
  exact compose (S := univ) (Eventually.of_forall fun _ => mem_univ _) (kernel_int hd hf x)
    (kernel_int hd hg x') (kernel_int hd hf x') (kernel_int hd hg x)
    (fun y _ w _ => h y w) fun y _ w _ => kernel_tp hx

lemma heat_half {d : ℝ≥0} (hd : d ≠ 0) (hf : Mild f) (ev : ∀ x, f (-x) = f x) (x : ℝ) :
    heat d f x = ∫ y in Ioi 0, f y * (gaussianPDFReal x d y + gaussianPDFReal x d (-y)) := by
  have i := kernel_int hd hf x
  have i' : Integrable fun y => f y * gaussianPDFReal x d (-y) := by
    refine i.comp_neg.congr (Eventually.of_forall fun y => ?_)
    simp only [ev]
  simp only [mul_add]
  rw [heat_kernel hd, integral_add i.integrableOn i'.integrableOn,
    ← integral_add_compl measurableSet_Ioi i, compl_Ioi]
  congr 1
  rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
  simp only [ev]

lemma cosh_order {x x' y w : ℝ} (h0 : 0 ≤ x) (hx : x ≤ x') (h1 : 0 ≤ y) (hy : y ≤ w) :
    Real.cosh (x * w) * Real.cosh (x' * y) ≤ Real.cosh (x * y) * Real.cosh (x' * w) := by
  have e : ∀ a b, Real.cosh a * Real.cosh b = (Real.cosh (a + b) + Real.cosh (a - b)) / 2 :=
    fun a b => by rw [Real.cosh_add, Real.cosh_sub]; ring
  rw [e, e]
  have k1 := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)
  have a1 : 0 ≤ x * w := mul_nonneg h0 (h1.trans hy)
  have a2 : 0 ≤ x' * y := mul_nonneg (h0.trans hx) h1
  have a3 : 0 ≤ x * y := mul_nonneg h0 h1
  have a4 : 0 ≤ x' * w := mul_nonneg (h0.trans hx) (h1.trans hy)
  have b1 : 0 ≤ (x' - x) * (w + y) := mul_nonneg (by linarith) (by linarith)
  have b2 : 0 ≤ (x' + x) * (w - y) := mul_nonneg (by linarith) (by linarith)
  have c1 : Real.cosh (x * w + x' * y) ≤ Real.cosh (x * y + x' * w) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
  have c2 : Real.cosh (x * w - x' * y) ≤ Real.cosh (x * y - x' * w) := by
    rw [Real.cosh_le_cosh, abs_of_nonpos (by nlinarith : x * y - x' * w ≤ 0), abs_le]
    constructor <;> nlinarith
  linarith

lemma kernel_even {d : ℝ≥0} (hd : d ≠ 0) (x y : ℝ) :
    gaussianPDFReal x d y + gaussianPDFReal x d (-y) = 2 * (√(2 * Real.pi * d))⁻¹ *
      Real.exp (-(x ^ 2 + y ^ 2) / (2 * d)) * Real.cosh (x / d * y) := by
  have hd0 := (d_pos hd).ne'
  simp only [gaussianPDFReal_def]
  rw [Real.cosh_eq]
  have e1 : Real.exp (-(y - x) ^ 2 / (2 * d)) =
      Real.exp (-(x ^ 2 + y ^ 2) / (2 * d)) * Real.exp (x / d * y) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have e2 : Real.exp (-(-y - x) ^ 2 / (2 * d)) =
      Real.exp (-(x ^ 2 + y ^ 2) / (2 * d)) * Real.exp (-(x / d * y)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e1, e2]; ring

/-- For even functions the order of quotients on the right is preserved. -/
lemma heat_tp_even (hf : Mild f) (hg : Mild g) (ef : ∀ x, f (-x) = f x) (eg : ∀ x, g (-x) = g x)
    (h : ∀ y w, 0 ≤ y → y ≤ w → f w * g y ≤ f y * g w) (d : ℝ≥0) {x x' : ℝ} (h0 : 0 ≤ x)
    (hx : x ≤ x') : heat d f x' * heat d g x ≤ heat d f x * heat d g x' := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa only [heat_none] using h x x' h0 hx
  have ii : ∀ {F : ℝ → ℝ}, Mild F → (∀ x, F (-x) = F x) → ∀ x, Integrable (fun y =>
      F y * (gaussianPDFReal x d y + gaussianPDFReal x d (-y))) (volume.restrict (Ioi 0)) :=
    fun {F} mF eF x => by
      have i := kernel_int hd mF x
      have i' : Integrable fun y => F y * gaussianPDFReal x d (-y) := by
        refine i.comp_neg.congr (Eventually.of_forall fun y => ?_)
        simp only [eF]
      simp only [mul_add]
      exact (i.add i').integrableOn
  simp only [heat_half hd hf ef, heat_half hd hg eg]
  refine compose (S := Ioi 0) (ae_restrict_mem measurableSet_Ioi) (ii hf ef x) (ii hg eg x')
    (ii hf ef x') (ii hg eg x) (fun y hy w _ => h y w (le_of_lt hy)) fun y hy w _ hyw => ?_
  simp only [kernel_even hd]
  have hd0 := d_pos hd
  have k := cosh_order (x := x / d) (x' := x' / d) (by positivity)
    (div_le_div_of_nonneg_right hx hd0.le) (le_of_lt hy : 0 ≤ y) hyw
  set A := 2 * (√(2 * Real.pi * d))⁻¹
  have A0 : 0 ≤ A := by positivity
  have e1 : Real.exp (-(x ^ 2 + w ^ 2) / (2 * d)) * Real.exp (-(x' ^ 2 + y ^ 2) / (2 * d)) =
      Real.exp (-(x ^ 2 + y ^ 2) / (2 * d)) * Real.exp (-(x' ^ 2 + w ^ 2) / (2 * d)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ = A ^ 2 * (Real.exp (-(x ^ 2 + w ^ 2) / (2 * d)) * Real.exp (-(x' ^ 2 + y ^ 2) / (2 * d))) *
        (Real.cosh (x / d * w) * Real.cosh (x' / d * y)) := by ring
    _ ≤ A ^ 2 * (Real.exp (-(x ^ 2 + w ^ 2) / (2 * d)) * Real.exp (-(x' ^ 2 + y ^ 2) / (2 * d))) *
        (Real.cosh (x / d * y) * Real.cosh (x' / d * w)) :=
        mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by rw [e1]; ring

/-- Even positive densities `q0` with derivatives `q1` and `q2` and Gaussian decay, for which
`q1 / q0` decreases, and `q2 / q0` increases on the right. -/
structure Bell (q0 q1 q2 : ℝ → ℝ) : Prop where
  d0 : ∀ x, HasDerivAt q0 (q1 x) x
  d1 : ∀ x, HasDerivAt q1 (q2 x) x
  t0 : Thin q0
  t1 : Thin q1
  t2 : Thin q2
  pos : ∀ x, 0 < q0 x
  even : ∀ x, q0 (-x) = q0 x
  lc : ∀ y w, y ≤ w → q1 w * q0 y ≤ q1 y * q0 w
  hm : ∀ y w, 0 ≤ y → y ≤ w → q0 w * q2 y ≤ q0 y * q2 w

section bell
variable {q0 q1 q2 : ℝ → ℝ}

lemma Bell.odd (h : Bell q0 q1 q2) (x : ℝ) : q1 (-x) = -q1 x := by
  have h1 : HasDerivAt (fun x => q0 (-x)) (-q1 (-x)) x := by
    have := (h.d0 (-x)).comp x (hasDerivAt_neg x)
    rwa [mul_neg_one] at this
  rw [funext h.even] at h1
  have := h1.unique (h.d0 x); linarith

lemma Bell.even2 (h : Bell q0 q1 q2) (x : ℝ) : q2 (-x) = q2 x := by
  have h1 : HasDerivAt (fun x => q1 (-x)) (-q2 (-x)) x := by
    have := (h.d1 (-x)).comp x (hasDerivAt_neg x)
    rwa [mul_neg_one] at this
  rw [funext h.odd] at h1
  have := h1.unique (h.d1 x).neg; linarith

lemma Bell.right (h : Bell q0 q1 q2) {x : ℝ} (hx : 0 ≤ x) : q1 x ≤ 0 := by
  have h0 : q1 0 = 0 := by have := h.odd 0; rw [neg_zero] at this; linarith
  have h1 := h.lc 0 x hx
  rw [h0, zero_mul] at h1
  by_contra hc
  exact absurd h1 (not_le.2 (mul_pos (not_le.1 hc) (h.pos 0)))

theorem Bell.heat (h : Bell q0 q1 q2) (d : ℝ≥0) : Bell (heat d q0) (heat d q1) (heat d q2) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa only [heat_none] using h
  have m0 := h.t0.mild
  have m1 := h.t1.mild
  have m2 := h.t2.mild
  refine ⟨heat_deriv_in hd (tame_of m0 m1 h.d0), heat_deriv_in hd (tame_of m1 m2 h.d1), h.t0.heat d,
    h.t1.heat d, h.t2.heat d, ?_, fun x => ?_, fun y w hy => heat_tp m1 m0 h.lc d hy,
    fun y w h0 hy => heat_tp_even m0 m2 h.even h.even2 h.hm d h0 hy⟩
  · intro x
    have : ∫ z, Real.exp (Real.log (q0 (x + z))) ∂(gau d) = GaussianRounds.heat d q0 x :=
      integral_congr_ae (Eventually.of_forall fun z => Real.exp_log (h.pos _))
    rw [← this]
    exact integral_exp_pos ((m0.int_shift d x).congr (Eventually.of_forall fun z =>
      (Real.exp_log (h.pos _)).symm))
  · rw [heat_neg]; congr 1; ext y; exact h.even y

/-- Multiplication by the exponential of a concave function. -/
theorem Bell.mul (h : Bell q0 q1 q2) {v v1 v2 : ℝ → ℝ} (e0 : ∀ x, HasDerivAt v (v1 x) x)
    (e1 : ∀ x, HasDerivAt v1 (v2 x) x) (ev : ∀ x, v (-x) = v x)
    (mv : Mild fun x => Real.exp (-v x)) (m1 : Mild v1) (m2 : Mild v2) (mono : Monotone v1)
    (r1 : ∀ x, 0 ≤ x → 0 ≤ v1 x) (r2 : ∀ y w, 0 ≤ y → y ≤ w → v2 w ≤ v2 y) :
    Bell (fun x => q0 x * Real.exp (-v x)) (fun x => (q1 x - v1 x * q0 x) * Real.exp (-v x))
      (fun x => (q2 x - 2 * v1 x * q1 x + (v1 x ^ 2 - v2 x) * q0 x) * Real.exp (-v x)) := by
  have dE : ∀ x, HasDerivAt (fun x => Real.exp (-v x)) (Real.exp (-v x) * -v1 x) x :=
    fun x => (e0 x).neg.exp
  refine ⟨fun x => ((h.d0 x).mul (dE x)).congr_deriv (by ring), fun x => ?_, h.t0.mul mv, ?_, ?_,
    fun x => mul_pos (h.pos x) (Real.exp_pos _), fun x => by rw [h.even, ev], fun y w hy => ?_,
    fun y w h0 hy => ?_⟩
  · refine (((h.d1 x).sub ((e1 x).mul (h.d0 x))).mul (dE x)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  · have a : Thin fun x => q1 x + q0 x * -v1 x := h.t1.add (h.t0.mul m1.neg)
    have := a.mul mv
    convert this using 2; ring
  · have a : Thin fun x => q2 x + (q1 x * (-2 * v1 x) + q0 x * (v1 x ^ 2 - v2 x)) :=
      h.t2.add ((h.t1.mul ((Mild.const (-2)).mul m1)).add (h.t0.mul (m1.sq.sub m2)))
    have := a.mul mv
    convert this using 2; ring
  · have E := mul_pos (Real.exp_pos (-v w)) (Real.exp_pos (-v y))
    have k1 := h.lc y w hy
    have k2 := mul_le_mul_of_nonneg_right (mono hy) (mul_pos (h.pos y) (h.pos w)).le
    have : (q1 w - v1 w * q0 w) * q0 y ≤ (q1 y - v1 y * q0 y) * q0 w := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this E.le]
  · have E := mul_pos (Real.exp_pos (-v w)) (Real.exp_pos (-v y))
    have hw := h0.trans hy
    have py := h.pos y
    have pw := h.pos w
    have k1 := h.hm y w h0 hy
    have k2 := h.lc y w hy
    have a1 := r1 y h0
    have a2 := mono hy
    have n1 := h.right hw
    have t1 : v1 y * (-q1 y * q0 w) ≤ v1 y * (-q1 w * q0 y) :=
      mul_le_mul_of_nonneg_left (by linarith) a1
    have t2 : v1 y * (-q1 w * q0 y) ≤ v1 w * (-q1 w * q0 y) :=
      mul_le_mul_of_nonneg_right a2 (mul_nonneg (by linarith) py.le)
    have t3 : v1 y ^ 2 - v2 y ≤ v1 w ^ 2 - v2 w := by
      have := pow_le_pow_left₀ a1 a2 2
      linarith [r2 y w h0 hy]
    have t4 := mul_le_mul_of_nonneg_right t3 (mul_pos py pw).le
    have : q0 w * (q2 y - 2 * v1 y * q1 y + (v1 y ^ 2 - v2 y) * q0 y) ≤
        q0 y * (q2 w - 2 * v1 w * q1 w + (v1 w ^ 2 - v2 w) * q0 w) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this E.le]

lemma Bell.scale (h : Bell q0 q1 q2) {a : ℝ} (ha : 0 < a) :
    Bell (fun x => a * q0 x) (fun x => a * q1 x) (fun x => a * q2 x) := by
  have t : ∀ {F : ℝ → ℝ}, Thin F → Thin fun x => a * F x := fun {F} hF => by
    have := hF.mul (Mild.const a)
    simpa only [mul_comm] using this
  refine ⟨fun x => (h.d0 x).const_mul a, fun x => (h.d1 x).const_mul a, t h.t0, t h.t1, t h.t2,
    fun x => mul_pos ha (h.pos x), fun x => by rw [h.even], fun y w hy => ?_, fun y w h0 hy => ?_⟩
  · have := mul_le_mul_of_nonneg_left (h.lc y w hy) (sq_nonneg a)
    nlinarith
  · have := mul_le_mul_of_nonneg_left (h.hm y w h0 hy) (sq_nonneg a)
    nlinarith

/-- The Gaussian density. -/
theorem bell_gauss {d : ℝ≥0} (hd : d ≠ 0) : Bell (gaussianPDFReal 0 d)
    (fun x => -(x / d) * gaussianPDFReal 0 d x)
    (fun x => (x ^ 2 / d ^ 2 - 1 / d) * gaussianPDFReal 0 d x) := by
  have hd0 := d_pos hd
  have t : Thin (gaussianPDFReal 0 d) := by
    refine ⟨measurable_gaussianPDFReal 0 d, (√(2 * Real.pi * d))⁻¹, 1 / (2 * d), by positivity,
      by positivity, fun x => le_of_eq ?_⟩
    rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    simp only [sub_zero]
    congr 2; field_simp
  have pos : ∀ x, 0 < gaussianPDFReal 0 d x := fun x => gaussianPDFReal_pos _ _ _ hd
  have dd : ∀ x, HasDerivAt (gaussianPDFReal 0 d) (-(x / d) * gaussianPDFReal 0 d x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * d)) (-(x / d)) x := by
      have := ((hasDerivAt_pow 2 x).neg.div_const (2 * (d : ℝ)))
      simp only [sub_zero]
      refine this.congr_deriv ?_
      simp; field_simp
    have := (h1.exp).const_mul ((√(2 * Real.pi * d))⁻¹)
    rw [gaussianPDFReal_def]
    refine this.congr_deriv ?_
    ring
  have m : Mild fun x : ℝ => x / d := by
    simpa only [div_eq_mul_inv] using Mild.id.mul (Mild.const (d : ℝ)⁻¹)
  refine ⟨dd, fun x => ?_, t, ?_, ?_, pos, fun x => ?_, fun y w hy => ?_, fun y w h0 hy => ?_⟩
  · refine ((((hasDerivAt_id x).div_const (d : ℝ)).neg).mul (dd x)).congr_deriv ?_
    simp; field_simp; ring
  · have := t.mul m.neg
    simpa only [mul_comm] using this
  · have := t.mul (m.sq.sub (Mild.const (1 / (d : ℝ))))
    simpa only [mul_comm, div_pow] using this
  · simp [gaussianPDFReal_def]
  · have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy hd0.le)
      (mul_pos (pos y) (pos w)).le
    nlinarith
  · have a : y ^ 2 / (d : ℝ) ^ 2 ≤ w ^ 2 / d ^ 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hy 2) (by positivity)
    have := mul_le_mul_of_nonneg_right a (mul_pos (pos y) (pos w)).le
    nlinarith

end bell

end GaussianRounds

#print axioms GaussianRounds.heat_symm
#print axioms GaussianRounds.Bell.heat
#print axioms GaussianRounds.Bell.mul
#print axioms GaussianRounds.bell_gauss
