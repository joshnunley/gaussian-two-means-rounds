import RoundHeat
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Derivatives of Gaussian averages, tilted averages, and the slope and curvature of a
logarithmic average. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

lemma heat_add {d : ℝ≥0} {f g : ℝ → ℝ} (hf : Mild f) (hg : Mild g) (x : ℝ) :
    heat d (fun y => f y + g y) x = heat d f x + heat d g x :=
  integral_add (hf.int_shift d x) (hg.int_shift d x)

lemma heat_smul (d : ℝ≥0) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    heat d (fun y => a * f y) x = a * heat d f x := integral_const_mul _ _

lemma heat_sub {d : ℝ≥0} {f g : ℝ → ℝ} (hf : Mild f) (hg : Mild g) (x : ℝ) :
    heat d (fun y => f y - g y) x = heat d f x - heat d g x :=
  integral_sub (hf.int_shift d x) (hg.int_shift d x)

lemma d_pos {d : ℝ≥0} (hd : d ≠ 0) : (0 : ℝ) < d := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hd)

/-- A Gaussian average is differentiable. -/
theorem heat_deriv {d : ℝ≥0} (hd : d ≠ 0) {f : ℝ → ℝ} (hf : Mild f) (x : ℝ) :
    HasDerivAt (heat d f) ((d : ℝ)⁻¹ * (heat d (fun y => f y * y) x - x * heat d f x)) x := by
  have hd0 := d_pos hd
  have e : ∀ h, heat d f (x + h) =
      ∫ z, f (x + z) * Real.exp (h / d * z - h ^ 2 / (2 * d)) ∂(gau d) := by
    intro h
    have := shift_density d (h / d)
      (F := fun z => f (x + z) * Real.exp (h / d * z - h ^ 2 / (2 * d)))
    rw [← this, heat]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [mul_assoc, ← Real.exp_add]
    have e1 : h / d * (z + d * (h / d)) - h ^ 2 / (2 * d) + (-(h / d * z) - d * (h / d) ^ 2 / 2) =
        0 := by field_simp; ring
    have e2 : x + h + z = x + (z + d * (h / d)) := by field_simp; ring
    rw [e1, e2]; simp
  obtain ⟨hm, A, c, hc, hA⟩ := hf.shift x
  have hA0 := Mild.nonneg hA
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gau d) (x₀ := (0 : ℝ))
    (s := Metric.ball 0 1) (F := fun h z => f (x + z) * Real.exp (h / d * z - h ^ 2 / (2 * d)))
    (F' := fun h z => f (x + z) * (Real.exp (h / d * z - h ^ 2 / (2 * d)) * (z / d - h / d)))
    (bound := fun z => A * Real.exp ((c + (d : ℝ)⁻¹ + 1) * |z|) * (d : ℝ)⁻¹)
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun h => (hm.mul (by fun_prop)).aestronglyMeasurable)
    (by simpa using hf.int_shift d x) ((hm.mul (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun z h hh => ?_)
    (((int_exp_abs d _).const_mul A).mul_const _) (Eventually.of_forall fun z h _ => ?_)
  · have h1 := key.2
    simp only [← e] at h1
    have h2 : ∫ z, f (x + z) * (Real.exp (0 / d * z - 0 ^ 2 / (2 * d)) * (z / d - 0 / d)) ∂(gau d) =
        (d : ℝ)⁻¹ * (heat d (fun y => f y * y) x - x * heat d f x) := by
      rw [heat, heat, ← integral_const_mul, ← integral_sub ((hf.mul Mild.id).int_shift d x)
        ((hf.int_shift d x).const_mul x), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp; ring
    rw [h2] at h1
    have h3 : HasDerivAt (fun y => y - x) 1 x := (hasDerivAt_id x).sub_const x
    have h4 := HasDerivAt.comp_of_eq x h1 h3 (sub_self x).symm
    simpa [Function.comp_def] using h4
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← sub_div, abs_div,
      abs_of_pos hd0]
    have h1 : Real.exp (h / d * z - h ^ 2 / (2 * d)) ≤ Real.exp ((d : ℝ)⁻¹ * |z|) := by
      refine Real.exp_le_exp.2 ?_
      have : h * z ≤ |z| := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hh.le)
      have h3 : h / d * z ≤ (d : ℝ)⁻¹ * |z| := by
        rw [div_mul_eq_mul_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have : 0 ≤ h ^ 2 / (2 * d) := by positivity
      linarith
    have h2 : |z - h| ≤ Real.exp |z| :=
      (abs_sub _ _).trans (by linarith [Real.add_one_le_exp |z|])
    have h3 : Real.exp ((c + (d : ℝ)⁻¹ + 1) * |z|) =
        Real.exp (c * |z|) * (Real.exp ((d : ℝ)⁻¹ * |z|) * Real.exp |z|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h3, div_eq_mul_inv]
    calc _ ≤ (A * Real.exp (c * |z|)) *
          (Real.exp ((d : ℝ)⁻¹ * |z|) * (Real.exp |z| * (d : ℝ)⁻¹)) := by
          refine mul_le_mul (hA z) ?_ (by positivity) (by positivity)
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
            (Real.exp_pos _).le
      _ = _ := by ring
  · have h1 : HasDerivAt (fun h : ℝ => h / d * z - h ^ 2 / (2 * d)) (z / d - h / d) h := by
      have a1 := ((hasDerivAt_id h).div_const (d : ℝ)).mul_const z
      have a2 := ((hasDerivAt_id h).pow 2).div_const (2 * (d : ℝ))
      refine (a1.sub a2).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    exact (h1.exp).const_mul _

lemma heat_cont {d : ℝ≥0} (hd : d ≠ 0) {f : ℝ → ℝ} (hf : Mild f) : Continuous (heat d f) :=
  continuous_iff_continuousAt.2 fun x => (heat_deriv hd hf x).continuousAt

/-- Functions differentiable off the origin, with local Lipschitz bounds of exponential growth. -/
def Tame (f f' : ℝ → ℝ) : Prop :=
  Mild f ∧ Mild f' ∧ (∀ y, y ≠ 0 → HasDerivAt f (f' y) y) ∧
    ∃ A c, 0 ≤ A ∧ 0 ≤ c ∧ ∀ x y, |f x - f y| ≤ A * Real.exp (c * (|x| + |y|)) * |x - y|

lemma Tame.mul {f f' g g' : ℝ → ℝ} (hf : Tame f f') (hg : Tame g g') :
    Tame (fun x => f x * g x) fun x => f' x * g x + f x * g' x := by
  obtain ⟨m1, m1', d1, A, c, hA, hc, h1⟩ := hf
  obtain ⟨m2, m2', d2, B, e, hB, he, h2⟩ := hg
  refine ⟨m1.mul m2, (m1'.mul m2).add (m1.mul m2'), fun y hy => (d1 y hy).mul (d2 y hy), ?_⟩
  obtain ⟨_, A1, c1, hc1, b1⟩ := m1
  obtain ⟨_, A2, c2, hc2, b2⟩ := m2
  have hA1 := Mild.nonneg b1
  have hA2 := Mild.nonneg b2
  refine ⟨A * A2 + A1 * B, c + c2 + (c1 + e), by positivity, by positivity, fun x y => ?_⟩
  have e0 : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  have k1 : Real.exp (c * (|x| + |y|)) * Real.exp (c2 * |x|) ≤
      Real.exp ((c + c2 + (c1 + e)) * (|x| + |y|)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := abs_nonneg x; have := abs_nonneg y
    have : 0 ≤ (c1 + e) * (|x| + |y|) := by positivity
    have : 0 ≤ c2 * |y| := by positivity
    nlinarith
  have k2 : Real.exp (c1 * |y|) * Real.exp (e * (|x| + |y|)) ≤
      Real.exp ((c + c2 + (c1 + e)) * (|x| + |y|)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := abs_nonneg x; have := abs_nonneg y
    have : 0 ≤ (c + c2) * (|x| + |y|) := by positivity
    have : 0 ≤ c1 * |x| := by positivity
    nlinarith
  rw [e0]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ A * Real.exp (c * (|x| + |y|)) * |x - y| * (A2 * Real.exp (c2 * |x|)) +
        A1 * Real.exp (c1 * |y|) * (B * Real.exp (e * (|x| + |y|)) * |x - y|) :=
        add_le_add (mul_le_mul (h1 x y) (b2 x) (abs_nonneg _) (by positivity))
          (mul_le_mul (b1 y) (h2 x y) (abs_nonneg _) (by positivity))
    _ = A * A2 * |x - y| * (Real.exp (c * (|x| + |y|)) * Real.exp (c2 * |x|)) +
        A1 * B * |x - y| * (Real.exp (c1 * |y|) * Real.exp (e * (|x| + |y|))) := by ring
    _ ≤ A * A2 * |x - y| * Real.exp ((c + c2 + (c1 + e)) * (|x| + |y|)) +
        A1 * B * |x - y| * Real.exp ((c + c2 + (c1 + e)) * (|x| + |y|)) :=
        add_le_add (mul_le_mul_of_nonneg_left k1 (by positivity))
          (mul_le_mul_of_nonneg_left k2 (by positivity))
    _ = _ := by ring

lemma Lip.tame {f f' : ℝ → ℝ} {L : ℝ} (h : Lip L f) (m : Mild f')
    (hd : ∀ y, y ≠ 0 → HasDerivAt f (f' y) y) : Tame f f' := by
  refine ⟨h.short.mild, m, hd, |L|, 0, abs_nonneg _, le_rfl, fun x y => (h x y).trans ?_⟩
  simpa using mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg (x - y))

lemma exp_diff (a b : ℝ) : |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a, max_comm]; exact this b a (le_of_not_ge h)
  rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)),
    abs_of_nonneg (sub_nonneg.2 h)]
  have h1 := Real.add_one_le_exp (b - a)
  have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
  rw [h2]; nlinarith [Real.exp_pos a]

lemma Lip.tame_exp {f f' : ℝ → ℝ} {L : ℝ} (h : Lip L f) (m : Mild f')
    (hd : ∀ y, y ≠ 0 → HasDerivAt f (f' y) y) (l : ℝ) :
    Tame (fun x => Real.exp (l * f x)) fun x => l * f' x * Real.exp (l * f x) := by
  have hL : 0 ≤ L := by have := (abs_nonneg _).trans (h 1 0); simpa using this
  refine ⟨h.short.exp l, ((Mild.const l).mul m).mul (h.short.exp l), fun y hy => ?_, ?_⟩
  · have := ((hd y hy).const_mul l).exp
    rwa [mul_comm] at this
  refine ⟨Real.exp (|l| * |f 0|) * (|l| * L), |l| * L, by positivity, by positivity, fun x y => ?_⟩
  refine (exp_diff _ _).trans ?_
  have h1 : ∀ z, l * f z ≤ |l| * |f 0| + |l| * L * |z| := fun z => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.growth z) (abs_nonneg _)
  have h2 : max (l * f x) (l * f y) ≤ |l| * |f 0| + |l| * L * (|x| + |y|) := by
    have a := h1 x; have b := h1 y
    have : 0 ≤ |l| * L * |x| := by positivity
    have : 0 ≤ |l| * L * |y| := by positivity
    exact max_le (by linarith) (by linarith)
  have h3 : |l * f x - l * f y| ≤ |l| * L * |x - y| := by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg _)
  calc _ ≤ Real.exp (|l| * |f 0| + |l| * L * (|x| + |y|)) * (|l| * L * |x - y|) :=
        mul_le_mul (Real.exp_le_exp.2 h2) h3 (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

/-- The derivative may be taken inside the average. -/
theorem heat_deriv_in {d : ℝ≥0} (hd : d ≠ 0) {f f' : ℝ → ℝ} (hf : Tame f f') (x : ℝ) :
    HasDerivAt (heat d f) (heat d f' x) x := by
  obtain ⟨m, m', der, A, c, hA, hc, h⟩ := hf
  have : NullSingletonClass (gau d) := nullSingletonClass_gaussianReal hd
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := gau d) (x₀ := x)
    (s := Metric.ball x 1) (F := fun y z => f (y + z)) (F' := fun z => f' (x + z))
    (bound := fun z => A * Real.exp (c * (2 * (|x| + 1))) * Real.exp (2 * c * |z|))
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun y => (m.shift y).1.aestronglyMeasurable) (m.int_shift d x)
    (m'.shift x).1.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    ((int_exp_abs d _).const_mul _) ?_).2
  · refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    have h0 : 0 ≤ A * Real.exp (c * (2 * (|x| + 1))) * Real.exp (2 * c * |z|) :=
      mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg h0]
    refine (h (y + z) (y' + z)).trans ?_
    rw [add_sub_add_right_eq_sub]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
    have k : ∀ y ∈ Metric.ball x 1, |y + z| ≤ |x| + 1 + |z| := fun y hy => by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have h1 := abs_add_le y z
      have h2 := abs_add_le (y - x) x
      rw [sub_add_cancel] at h2
      linarith
    have := mul_le_mul_of_nonneg_left (add_le_add (k y hy) (k y' hy')) hc
    linarith
  · have h1 : ∀ᵐ z ∂(gau d), z ≠ -x := by
      rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      exact measure_singleton _
    filter_upwards [h1] with z hz
    have h2 := der (x + z) (by contrapose! hz; linarith)
    simpa using h2.comp_add_const x z

/-- Average under the density proportional to `exp (l * f)` times the Gaussian step from `x`. -/
def tilt (l : ℝ) (d : ℝ≥0) (f φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  heat d (fun y => φ y * Real.exp (l * f y)) x / heat d (fun y => Real.exp (l * f y)) x

section tilt
variable {l : ℝ} {d : ℝ≥0} {f φ ψ : ℝ → ℝ}

lemma tilt_add (hf : Short f) (h1 : Mild φ) (h2 : Mild ψ) (x : ℝ) :
    tilt l d f (fun y => φ y + ψ y) x = tilt l d f φ x + tilt l d f ψ x := by
  unfold tilt
  simp only [add_mul]
  rw [heat_add (h1.mul (hf.exp l)) (h2.mul (hf.exp l)), add_div]

lemma tilt_smul (a x : ℝ) : tilt l d f (fun y => a * φ y) x = a * tilt l d f φ x := by
  unfold tilt
  simp only [mul_assoc]
  rw [heat_smul, mul_div_assoc]

lemma tilt_sub (hf : Short f) (h1 : Mild φ) (h2 : Mild ψ) (x : ℝ) :
    tilt l d f (fun y => φ y - ψ y) x = tilt l d f φ x - tilt l d f ψ x := by
  unfold tilt
  simp only [sub_mul]
  rw [heat_sub (h1.mul (hf.exp l)) (h2.mul (hf.exp l)), sub_div]

lemma tilt_const (hf : Short f) (a x : ℝ) : tilt l d f (fun _ => a) x = a := by
  unfold tilt
  rw [heat_smul, mul_div_assoc, div_self (heat_exp_pos hf l d x).ne', mul_one]

lemma tilt_mono (hf : Short f) (h1 : Mild φ) (h2 : Mild ψ) (h : ∀ y, φ y ≤ ψ y) (x : ℝ) :
    tilt l d f φ x ≤ tilt l d f ψ x :=
  div_le_div_of_nonneg_right (heat_mono (h1.mul (hf.exp l)) (h2.mul (hf.exp l))
    (fun y => mul_le_mul_of_nonneg_right (h y) (Real.exp_pos _).le) x) (heat_exp_pos hf l d x).le

lemma tilt_nonneg (h : ∀ y, 0 ≤ φ y) (x : ℝ) : 0 ≤ tilt l d f φ x :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (h _) (Real.exp_pos _).le)
    (integral_nonneg fun _ => (Real.exp_pos _).le)

lemma tilt_abs (hf : Short f) (h1 : Mild φ) {C : ℝ} (h : ∀ y, |φ y| ≤ C) (x : ℝ) :
    |tilt l d f φ x| ≤ C := by
  rw [abs_le]
  have a := tilt_mono (l := l) (d := d) hf (Mild.const (-C)) h1 (fun y => (abs_le.1 (h y)).1) x
  have b := tilt_mono (l := l) (d := d) hf h1 (Mild.const C) (fun y => (abs_le.1 (h y)).2) x
  rw [tilt_const hf] at a b
  exact ⟨a, b⟩

/-- Covariance under the tilted average. -/
def cov (l : ℝ) (d : ℝ≥0) (f φ ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  tilt l d f (fun y => φ y * ψ y) x - tilt l d f φ x * tilt l d f ψ x

/-- Derivative of a tilted average, without derivatives of the integrand. -/
theorem tilt_deriv (hd : d ≠ 0) (hf : Short f) (h1 : Mild φ) (x : ℝ) :
    HasDerivAt (tilt l d f φ) ((d : ℝ)⁻¹ * cov l d f φ (fun y => y) x) x := by
  have hp := (heat_exp_pos hf l d x).ne'
  have a := (heat_deriv hd (h1.mul (hf.exp l)) x).div (heat_deriv hd (hf.exp l) x) hp
  refine a.congr_deriv ?_
  unfold cov tilt
  have e1 : (fun y => φ y * Real.exp (l * f y) * y) = fun y => φ y * y * Real.exp (l * f y) := by
    ext y; ring
  have e2 : (fun y => Real.exp (l * f y) * y) = fun y => y * Real.exp (l * f y) := by
    ext y; ring
  rw [e1, e2]
  field_simp
  ring

/-- Derivative of a tilted average through derivatives of the integrand. -/
theorem tilt_deriv_in (hd : d ≠ 0) {s φ' : ℝ → ℝ} {L : ℝ} (hf : Lip L f) (hs : Mild s)
    (hfs : ∀ y, y ≠ 0 → HasDerivAt f (s y) y) (h1 : Tame φ φ') (x : ℝ) :
    HasDerivAt (tilt l d f φ) (tilt l d f φ' x + l * cov l d f φ s x) x := by
  have hp := (heat_exp_pos hf.short l d x).ne'
  have h2 := hf.tame_exp hs hfs l
  have a := (heat_deriv_in hd (h1.mul h2) x).div (heat_deriv_in hd h2 x) hp
  refine a.congr_deriv ?_
  unfold cov tilt
  have e1 : heat d (fun y => φ' y * Real.exp (l * f y) + φ y * (l * s y * Real.exp (l * f y))) x =
      heat d (fun y => φ' y * Real.exp (l * f y)) x +
        l * heat d (fun y => φ y * s y * Real.exp (l * f y)) x := by
    rw [← heat_smul, ← heat_add (h1.2.1.mul (hf.short.exp l))
      ((Mild.const l).mul ((h1.1.mul hs).mul (hf.short.exp l)))]
    congr 1; ext y; ring
  have e2 : heat d (fun y => l * s y * Real.exp (l * f y)) x =
      l * heat d (fun y => s y * Real.exp (l * f y)) x := by
    rw [← heat_smul]; congr 1; ext y; ring
  rw [e1, e2]
  field_simp
  ring

end tilt

end GaussianRounds

#print axioms GaussianRounds.tilt_deriv
#print axioms GaussianRounds.tilt_deriv_in
