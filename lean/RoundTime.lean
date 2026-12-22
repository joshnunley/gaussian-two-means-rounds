import RoundBell
import RoundClass
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Time derivatives of averages along the forward motion. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {p : ℕ → ℝ → ℝ} {q0 q1 q2 : ℝ → ℝ}

/-- Growth at most exponential, uniformly for bounded variances. -/
lemma Mild.heat_le {f : ℝ → ℝ} (h : Mild f) (T : ℝ≥0) : ∃ A c, 0 ≤ A ∧ 0 ≤ c ∧ ∀ d ≤ T, ∀ x,
    |heat d f x| ≤ A * Real.exp (c * |x|) := by
  have h' := h
  obtain ⟨m, A, c, hc, hA⟩ := h'
  have hA0 := Mild.nonneg hA
  refine ⟨A * ∫ z, Real.exp (c * √T * |z|) ∂(gau 1), c,
    mul_nonneg hA0 (integral_nonneg fun _ => (Real.exp_pos _).le), hc, fun d hd x => ?_⟩
  rw [heat_scale d m]
  refine abs_integral_le_integral_abs.trans ?_
  rw [mul_right_comm, ← integral_const_mul]
  refine integral_mono ((h.scale x (√d)).int 1).abs ((int_exp_abs 1 _).const_mul _) fun z => ?_
  refine (hA _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0
  have h1 : |x + √(d : ℝ) * z| ≤ |x| + √(T : ℝ) * |z| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hd)) (abs_nonneg _)
  have := mul_le_mul_of_nonneg_left h1 hc
  linarith

/-- The average that moves with the logarithmic derivatives. -/
def tide (p : ℕ → ℝ → ℝ) (t x : ℝ) : ℝ := heat t.toNNReal (p 0) x

lemma tide_time (h : Jet p) {t : ℝ} (ht : 0 < t) (x : ℝ) : HasDerivAt (fun t => tide p t x)
    (tide p t x * (1 / 2 * (bow p 1 t x + bow p 0 t x ^ 2))) t := by
  refine (heat_time (h.milds 0) (h.milds 1) (h.milds 2) (h.der 0) (h.der 1) ht x).congr_deriv ?_
  have hp := (heat_pos h t.toNNReal x).ne'
  change _ = heat t.toNNReal (p 0) x * (1 / 2 * (heat t.toNNReal (p 2) x / heat t.toNNReal (p 0) x -
    heat t.toNNReal (p 1) x / heat t.toNNReal (p 0) x *
      (heat t.toNNReal (p 1) x / heat t.toNNReal (p 0) x) +
        (heat t.toNNReal (p 1) x / heat t.toNNReal (p 0) x) ^ 2))
  field_simp; ring

lemma jet_space (h : Jet p) (x : ℝ) : HasDerivAt (p 0) (p 0 x * co p 0 x) x := by
  refine (h.der 0 x).congr_deriv ?_
  change p 1 x = p 0 x * (p 1 x / p 0 x)
  rw [mul_div_cancel₀ _ (h.pos x).ne']

/-- Bounded measurable functions. -/
def Flat (g : ℝ → ℝ) : Prop := Measurable g ∧ ∃ A, ∀ x, |g x| ≤ A

lemma Flat.mild {g : ℝ → ℝ} (h : Flat g) : Mild g := by
  obtain ⟨m, A, hA⟩ := h; exact .bdd m hA

lemma Flat.mul {f g : ℝ → ℝ} (hf : Flat f) (hg : Flat g) : Flat fun x => f x * g x := by
  obtain ⟨m, A, hA⟩ := hf
  obtain ⟨n, B, hB⟩ := hg
  exact ⟨m.mul n, A * B, bdd_mul hA hB⟩

lemma Flat.add {f g : ℝ → ℝ} (hf : Flat f) (hg : Flat g) : Flat fun x => f x + g x := by
  obtain ⟨m, A, hA⟩ := hf
  obtain ⟨n, B, hB⟩ := hg
  exact ⟨m.add n, A + B, fun x => (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

lemma Flat.const (a : ℝ) : Flat fun _ => a := ⟨measurable_const, |a|, fun _ => le_rfl⟩

lemma Flat.sub {f g : ℝ → ℝ} (hf : Flat f) (hg : Flat g) : Flat fun x => f x - g x := by
  have := hf.add ((Flat.const (-1)).mul hg)
  convert this using 2; ring

lemma Flat.pow {f : ℝ → ℝ} (hf : Flat f) : ∀ n : ℕ, Flat fun x => f x ^ n
  | 0 => by simpa using Flat.const 1
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

lemma co_flat (h : Jet p) (n : ℕ) : Flat (co p n) := by
  obtain ⟨C, _, hC⟩ := bow_bdd h n
  rw [← bow_zero]
  exact ⟨((bow_cont h n).comp (Continuous.prodMk_right 0)).measurable, C, hC 0⟩

/-- Integration by parts on the line with Gaussian decay. -/
lemma line_parts {f f' g g' : ℝ → ℝ} (df : ∀ x, HasDerivAt f (f' x) x)
    (dg : ∀ x, HasDerivAt g (g' x) x) (tf : Thin f) (tf' : Thin f') (mg : Mild g) (mg' : Mild g') :
    ∫ x, f' x * g x = -∫ x, f x * g' x := by
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (v := g) (u' := f') (v' := g')
    (fun x _ => df x) (fun x _ => dg x) (tf.mul mg').int (tf'.mul mg).int (tf.mul mg).int
  linarith

/-- The second derivative of the density moves to the other factor. -/
lemma parts_two (B : Bell q0 q1 q2) (J : Jet p) {G G1 G2 : ℝ → ℝ} (d : ∀ x, HasDerivAt G (G1 x) x)
    (d' : ∀ x, HasDerivAt G1 (G2 x) x) (h0 : Flat G) (h1 : Flat G1) (h2 : Flat G2) :
    ∫ x, q2 x * (p 0 x * G x) = ∫ x, q0 x * (p 0 x * ((co p 1 x + co p 0 x ^ 2) * G x +
      2 * co p 0 x * G1 x + G2 x)) := by
  have c0 := co_flat J 0
  have c1 := co_flat J 1
  have e1 : ∀ x, HasDerivAt (fun x => p 0 x * G x) (p 0 x * (co p 0 x * G x + G1 x)) x := fun x =>
    ((jet_space J x).mul (d x)).congr_deriv (by ring)
  have e2 : ∀ x, HasDerivAt (fun x => p 0 x * (co p 0 x * G x + G1 x))
      (p 0 x * ((co p 1 x + co p 0 x ^ 2) * G x + 2 * co p 0 x * G1 x + G2 x)) x := fun x => by
    refine ((jet_space J x).mul (((co_deriv J x 0 (by norm_num)).mul (d x)).add (d' x))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have m0 : Mild fun x => p 0 x * G x := J.mild.mul h0.mild
  have m1 : Mild fun x => p 0 x * (co p 0 x * G x + G1 x) := J.mild.mul ((c0.mul h0).add h1).mild
  have m2 : Mild fun x => p 0 x * ((co p 1 x + co p 0 x ^ 2) * G x + 2 * co p 0 x * G1 x + G2 x) :=
    J.mild.mul ((((c1.add (c0.pow 2)).mul h0).add (((Flat.const 2).mul c0).mul h1)).add h2).mild
  rw [line_parts B.d1 e1 B.t1 B.t2 m0 m1, line_parts B.d0 e2 B.t0 B.t1 m1 m2, neg_neg]

/-- Time derivative of an average along the forward motion, before integration by parts. -/
theorem flow_deriv (B : Bell q0 q1 q2) (J : Jet p) {T s0 s : ℝ} (h0 : s0 < s) (h1 : s < T)
    {G G' : ℝ → ℝ → ℝ} (mG : ∀ t, Measurable (G t)) (mG' : ∀ t, Measurable (G' t)) {A : ℝ}
    (bG : ∀ t x, |G t x| ≤ A) (bG' : ∀ t x, |G' t x| ≤ A)
    (dG : ∀ t, 0 < t → ∀ x, HasDerivAt (fun t => G t x) (G' t x) t) :
    HasDerivAt (fun s => ∫ x, heat (s - s0).toNNReal q0 x * (tide p (T - s) x * G (T - s) x))
      (∫ x, (1 / 2 * heat (s - s0).toNNReal q2 x * (tide p (T - s) x * G (T - s) x) -
        heat (s - s0).toNNReal q0 x * (tide p (T - s) x * (1 / 2 * (bow p 1 (T - s) x +
          bow p 0 (T - s) x ^ 2) * G (T - s) x + G' (T - s) x)))) s := by
  set D := (T - s0).toNNReal
  obtain ⟨C0, β0, c0, hβ0, t0⟩ := B.t0.heat_le D
  obtain ⟨C2, β2, c2, hβ2, t2⟩ := B.t2.heat_le D
  obtain ⟨E, c, hE, hc, hp⟩ := J.mild.heat_le D
  obtain ⟨K0, k0, hK0⟩ := bow_bdd J 0
  obtain ⟨K1, k1, hK1⟩ := bow_bdd J 1
  have A0 : 0 ≤ A := (abs_nonneg _).trans (bG 0 0)
  set K := 1 / 2 * (K1 + K0 ^ 2) * A + A
  have K' : 0 ≤ K := by positivity
  have thin : ∀ {C β : ℝ}, 0 ≤ C → 0 < β → Thin fun x : ℝ => C * Real.exp (-β * x ^ 2) :=
    fun {C β} hC hβ => ⟨by fun_prop, C, β, hC, hβ, fun x => by
      rw [abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)]⟩
  have bint : Integrable fun x : ℝ => (1 / 2 * (C2 * Real.exp (-β2 * x ^ 2)) *
      (E * Real.exp (c * |x|) * A)) + C0 * Real.exp (-β0 * x ^ 2) * (E * Real.exp (c * |x|) * K) := by
    have m : ∀ a : ℝ, Mild fun x : ℝ => E * Real.exp (c * |x|) * a := fun a =>
      ((Mild.const E).mul (lip_abs.short.exp c)).mul (Mild.const a)
    have a1 := ((thin c2 hβ2).mul (m A)).int.const_mul (1 / 2)
    have a2 := ((thin c0 hβ0).mul (m K)).int
    refine (a1.add a2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have near : ∀ r ∈ Ioo s0 T, (r - s0).toNNReal ≤ D ∧ (T - r).toNNReal ≤ D := fun r hr =>
    ⟨Real.toNNReal_le_toNNReal (by linarith [hr.2]), Real.toNNReal_le_toNNReal (by linarith [hr.1])⟩
  have mt : ∀ t, Measurable (tide p t) := fun t => (J.heat t.toNNReal).mild.1
  have mb : ∀ n t, Measurable (bow p n t) := fun n t =>
    ((bow_cont J n).comp (Continuous.prodMk_right t)).measurable
  have mq0 : ∀ d, Measurable (heat d q0) := fun d => (B.heat d).t0.1
  have mq2 : ∀ d, Measurable (heat d q2) := fun d => (B.heat d).t2.1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s)
    (s := Ioo s0 T)
    (F := fun s x => heat (s - s0).toNNReal q0 x * (tide p (T - s) x * G (T - s) x))
    (F' := fun s x => 1 / 2 * heat (s - s0).toNNReal q2 x * (tide p (T - s) x * G (T - s) x) -
        heat (s - s0).toNNReal q0 x * (tide p (T - s) x * (1 / 2 * (bow p 1 (T - s) x +
          bow p 0 (T - s) x ^ 2) * G (T - s) x + G' (T - s) x)))
    (Ioo_mem_nhds h0 h1)
    (Eventually.of_forall fun r => ((mq0 _).mul ((mt _).mul (mG _))).aestronglyMeasurable)
    (((B.heat _).t0.mul ((J.heat _).mild.mul (Flat.mild ⟨mG _, A, bG _⟩))).int)
    ((((measurable_const.mul (mq2 _)).mul ((mt _).mul (mG _))).sub ((mq0 _).mul ((mt _).mul
      (((measurable_const.mul ((mb 1 _).add ((mb 0 _).pow_const 2))).mul (mG _)).add
        (mG' _))))).aestronglyMeasurable)
    (Eventually.of_forall fun x r hr => ?_) bint (Eventually.of_forall fun x r hr => ?_)
  · exact key.2
  · obtain ⟨n1, n2⟩ := near r hr
    have a1 := t0 _ n1 x
    have a2 := t2 _ n1 x
    have a3 : |tide p (T - r) x| ≤ E * Real.exp (c * |x|) := hp _ n2 x
    have a4 : |tide p (T - r) x * G (T - r) x| ≤ E * Real.exp (c * |x|) * A := by
      rw [abs_mul]; exact mul_le_mul a3 (bG _ _) (abs_nonneg _) (by positivity)
    have a5 : |1 / 2 * (bow p 1 (T - r) x + bow p 0 (T - r) x ^ 2) * G (T - r) x + G' (T - r) x| ≤ K := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (bG' _ _))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hK1 _ _) ?_))
        (by norm_num)) (bG _ _) (abs_nonneg _) (by positivity)
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK0 _ _) 2
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left a2 (by norm_num)) a4 (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul a1 (mul_le_mul a3 a5 (abs_nonneg _) (by positivity)) (by positivity)
        (by positivity)
  · have r0 : 0 < r - s0 := by linarith [hr.1]
    have r1 : 0 < T - r := by linarith [hr.2]
    have e1 : HasDerivAt (fun r => heat (r - s0).toNNReal q0 x)
        (1 / 2 * heat (r - s0).toNNReal q2 x) r := by
      have := (heat_time B.t0.mild B.t1.mild B.t2.mild B.d0 B.d1 r0 x).comp r
        ((hasDerivAt_id r).sub_const s0)
      rwa [mul_one] at this
    have e2 : ∀ {F : ℝ → ℝ} {F' : ℝ}, HasDerivAt F F' (T - r) → HasDerivAt (fun r => F (T - r)) (-F') r :=
      fun {F F'} hF => by
        have := hF.comp r ((hasDerivAt_id r).const_sub T)
        rwa [mul_neg_one] at this
    refine (e1.mul ((e2 (tide_time J r1 x)).mul (e2 (dG _ r1 x)))).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring

/-- Time derivative of an average along the forward motion, after integration by parts. -/
theorem flow_parts (B : Bell q0 q1 q2) (J : Jet p) {T s0 s : ℝ} (h0 : s0 < s) (h1 : s < T)
    {G Gx Gxx G' : ℝ → ℝ → ℝ} (f0 : ∀ t, Flat (G t)) (f1 : ∀ t, Flat (Gx t))
    (f2 : ∀ t, Flat (Gxx t)) (f' : ∀ t, Flat (G' t)) {A : ℝ}
    (bG : ∀ t x, |G t x| ≤ A) (bG' : ∀ t x, |G' t x| ≤ A)
    (dG : ∀ t, 0 < t → ∀ x, HasDerivAt (fun t => G t x) (G' t x) t)
    (dx : ∀ t x, HasDerivAt (G t) (Gx t x) x) (dxx : ∀ t x, HasDerivAt (Gx t) (Gxx t x) x) :
    HasDerivAt (fun s => ∫ x, heat (s - s0).toNNReal q0 x * (tide p (T - s) x * G (T - s) x))
      (∫ x, heat (s - s0).toNNReal q0 x * (tide p (T - s) x * (1 / 2 * Gxx (T - s) x +
        bow p 0 (T - s) x * Gx (T - s) x - G' (T - s) x))) s := by
  refine (flow_deriv B J h0 h1 (fun t => (f0 t).1) (fun t => (f' t).1) bG bG' dG).congr_deriv ?_
  set t := T - s
  have B' := B.heat (s - s0).toNNReal
  have J' := J.heat t.toNNReal
  have k := parts_two B' J' (dx t) (dxx t) (f0 t) (f1 t) (f2 t)
  have c0 : Flat (bow p 0 t) := co_flat J' 0
  have c1 : Flat (bow p 1 t) := co_flat J' 1
  have i1 : Integrable fun x => heat (s - s0).toNNReal q2 x * (tide p t x * G t x) :=
    (B'.t2.mul (J'.mild.mul (f0 t).mild)).int
  have w1 := (((Flat.const (1 / 2)).mul (c1.add (c0.pow 2))).mul (f0 t)).add (f' t)
  have w2 := (((c1.add (c0.pow 2)).mul (f0 t)).add (((Flat.const 2).mul c0).mul (f1 t))).add (f2 t)
  have i2 : Integrable fun x => heat (s - s0).toNNReal q0 x * (tide p t x * (1 / 2 *
      (bow p 1 t x + bow p 0 t x ^ 2) * G t x + G' t x)) := (B'.t0.mul (J'.mild.mul w1.mild)).int
  have i3 : Integrable fun x => heat (s - s0).toNNReal q0 x * (tide p t x * ((bow p 1 t x +
      bow p 0 t x ^ 2) * G t x + 2 * bow p 0 t x * Gx t x + Gxx t x)) :=
    (B'.t0.mul (J'.mild.mul w2.mild)).int
  have e1 : ∫ x, (1 / 2 * heat (s - s0).toNNReal q2 x * (tide p t x * G t x) -
      heat (s - s0).toNNReal q0 x * (tide p t x * (1 / 2 * (bow p 1 t x + bow p 0 t x ^ 2) *
        G t x + G' t x))) = 1 / 2 * (∫ x, heat (s - s0).toNNReal q2 x * (tide p t x * G t x)) -
      ∫ x, heat (s - s0).toNNReal q0 x * (tide p t x * (1 / 2 * (bow p 1 t x + bow p 0 t x ^ 2) *
        G t x + G' t x)) := by
    rw [← integral_const_mul, ← integral_sub (i1.const_mul _) i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  rw [e1]
  have k' : ∫ x, heat (s - s0).toNNReal q2 x * (tide p t x * G t x) =
      ∫ x, heat (s - s0).toNNReal q0 x * (tide p t x * ((bow p 1 t x + bow p 0 t x ^ 2) * G t x +
        2 * bow p 0 t x * Gx t x + Gxx t x)) := k
  rw [k', ← integral_const_mul, ← integral_sub (i3.const_mul _) i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

end GaussianRounds

#print axioms GaussianRounds.flow_parts
