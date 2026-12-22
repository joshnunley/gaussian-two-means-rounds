import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A bounded Lipschitz function on the line is close to one with three bounded derivatives. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution

noncomputable section

namespace GaussianRounds

/-- Average of `f` with a weight `k`. -/
def blur (k f : ℝ → ℝ) (x : ℝ) : ℝ := (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x

/-- The weights that are used here. -/
structure Weight (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  short : HasCompactSupport k

lemma Weight.next {k : ℝ → ℝ} (h : Weight k) : Weight (deriv k) :=
  ⟨(contDiff_infty_iff_deriv.1 h.smooth).2, h.short.deriv⟩

variable {f k : ℝ → ℝ} {B : ℝ}

lemma blur_deriv (h : Weight k) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (blur k f) (blur (deriv k) f x) x :=
  h.short.hasDerivAt_convolution_left _ (h.smooth.of_le (by exact_mod_cast le_top))
    hf.locallyIntegrable x

lemma blur_bdd (h : Weight k) (hB : ∀ x, |f x| ≤ B) (x : ℝ) : |blur k f x| ≤ (∫ t, |k t|) * B := by
  have e : blur k f x = ∫ t, k t * f (x - t) := rfl
  have i : Integrable k volume := h.smooth.continuous.integrable_of_hasCompactSupport h.short
  have a : ∫ t, |k t| * B = (∫ t, |k t|) * B := integral_mul_const B _
  rw [e, ← a, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i.abs.mul_const B) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

/-- **Smooth approximation.** -/
theorem smooth_near {L : ℝ} (hL : ∀ x y, |f x - f y| ≤ L * |x - y|) (hB : ∀ x, |f x| ≤ B) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (p p1 p2 p3 : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ x, HasDerivAt p (p1 x) x) ∧
      (∀ x, HasDerivAt p1 (p2 x) x) ∧ (∀ x, HasDerivAt p2 (p3 x) x) ∧ Continuous p3 ∧
      (∀ x, |p x| ≤ C) ∧ (∀ x, |p1 x| ≤ C) ∧ (∀ x, |p2 x| ≤ C) ∧ (∀ x, |p3 x| ≤ C) ∧
      ∀ x, |p x - f x| ≤ δ := by
  have L0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (hL 1 0)
  have hf : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L, L0⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; exact hL x y
  have r0 : 0 < δ / (L + 1) := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨δ / (L + 1) / 2, δ / (L + 1), by positivity, by linarith⟩
  set k := b.normed volume
  have h0 : Weight k := ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩
  have h1 := h0.next
  have h2 := h1.next
  have h3 := h2.next
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have nn : ∀ k : ℝ → ℝ, 0 ≤ (∫ t, |k t|) * B := fun k =>
    mul_nonneg (integral_nonneg fun _ => abs_nonneg _) B0
  refine ⟨blur k f, blur (deriv k) f, blur (deriv (deriv k)) f, blur (deriv (deriv (deriv k))) f,
    (∫ t, |k t|) * B + (∫ t, |deriv k t|) * B + (∫ t, |deriv (deriv k) t|) * B +
      (∫ t, |deriv (deriv (deriv k)) t|) * B, ?_, blur_deriv h0 hf, blur_deriv h1 hf,
    blur_deriv h2 hf, ?_, fun x => (blur_bdd h0 hB x).trans ?_, fun x => (blur_bdd h1 hB x).trans ?_,
    fun x => (blur_bdd h2 hB x).trans ?_, fun x => (blur_bdd h3 hB x).trans ?_, fun x => ?_⟩
  · linarith [nn k, nn (deriv k), nn (deriv (deriv k)), nn (deriv (deriv (deriv k)))]
  · exact continuous_iff_continuousAt.2 fun x => (blur_deriv h3 hf x).continuousAt
  · linarith [nn (deriv k), nn (deriv (deriv k)), nn (deriv (deriv (deriv k)))]
  · linarith [nn k, nn (deriv (deriv k)), nn (deriv (deriv (deriv k)))]
  · linarith [nn k, nn (deriv k), nn (deriv (deriv (deriv k)))]
  · linarith [nn k, nn (deriv k), nn (deriv (deriv k))]
  · rw [← Real.dist_eq]
    refine b.dist_normed_convolution_le hf.aestronglyMeasurable fun y hy => ?_
    rw [Real.dist_eq]
    have a : |y - x| < δ / (L + 1) := by simpa [Real.dist_eq] using hy
    calc |f y - f x| ≤ L * |y - x| := hL y x
      _ ≤ (L + 1) * (δ / (L + 1)) := mul_le_mul (by linarith) a.le (abs_nonneg _) (by linarith)
      _ = δ := by field_simp

end GaussianRounds

#print axioms GaussianRounds.smooth_near
