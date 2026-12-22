import RoundMerge

/-! Order along the tilted transitions. Ratios of averages increase with the starting point, a shift
of the starting point is a linear change of the end value, and averages of functions of linear growth
stay of linear growth. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

/-- Association. If the ratio of `a` to `b` increases, it increases on average under an increasing
weight. -/
lemma assoc {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b w : ℝ → ℝ} (ia : Integrable a ν)
    (ib : Integrable b ν) (iaw : Integrable (fun z => a z * w z) ν)
    (ibw : Integrable (fun z => b z * w z) ν) (hw : Monotone w)
    (h : ∀ y z, y ≤ z → a y * b z ≤ a z * b y) :
    (∫ z, a z ∂ν) * ∫ z, b z * w z ∂ν ≤ (∫ z, a z * w z ∂ν) * ∫ z, b z ∂ν := by
  have p : ∀ q : ℝ × ℝ, 0 ≤ (a q.1 * b q.2 - a q.2 * b q.1) * (w q.1 - w q.2) := fun q => by
    rcases le_total q.1 q.2 with k | k
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (h _ _ k)) (sub_nonpos.2 (hw k))
    · exact mul_nonneg (sub_nonneg.2 (h _ _ k)) (sub_nonneg.2 (hw k))
  have e : ∀ q : ℝ × ℝ, (a q.1 * b q.2 - a q.2 * b q.1) * (w q.1 - w q.2) =
      ((a q.1 * w q.1) * b q.2 - a q.1 * (b q.2 * w q.2)) -
        ((b q.1 * w q.1) * a q.2 - b q.1 * (a q.2 * w q.2)) := fun q => by ring
  have i1 : Integrable (fun q : ℝ × ℝ => a q.1 * w q.1 * b q.2) (ν.prod ν) := iaw.mul_prod ib
  have i2 : Integrable (fun q : ℝ × ℝ => a q.1 * (b q.2 * w q.2)) (ν.prod ν) := ia.mul_prod ibw
  have i3 : Integrable (fun q : ℝ × ℝ => b q.1 * w q.1 * a q.2) (ν.prod ν) := ibw.mul_prod ia
  have i4 : Integrable (fun q : ℝ × ℝ => b q.1 * (a q.2 * w q.2)) (ν.prod ν) := ib.mul_prod iaw
  have i5 : Integrable (fun q : ℝ × ℝ => a q.1 * w q.1 * b q.2 - a q.1 * (b q.2 * w q.2))
    (ν.prod ν) := i1.sub i2
  have i6 : Integrable (fun q : ℝ × ℝ => b q.1 * w q.1 * a q.2 - b q.1 * (a q.2 * w q.2))
    (ν.prod ν) := i3.sub i4
  have t : 0 ≤ ∫ q, (a q.1 * b q.2 - a q.2 * b q.1) * (w q.1 - w q.2) ∂(ν.prod ν) :=
    integral_nonneg p
  simp only [e] at t
  rw [integral_sub i5 i6, integral_sub i1 i2, integral_sub i3 i4,
    integral_prod_mul (fun z => a z * w z) b, integral_prod_mul a (fun z => b z * w z),
    integral_prod_mul (fun z => b z * w z) a, integral_prod_mul b (fun z => a z * w z)] at t
  linarith

/-- Averages from a shifted starting point. -/
lemma heat_move {d : ℝ≥0} (hd : d ≠ 0) (F : ℝ → ℝ) (x h : ℝ) : heat d F (x + h) =
    Real.exp (-(h ^ 2 / (2 * d))) * ∫ z, F (x + z) * Real.exp (h / d * z) ∂(gau d) := by
  have hd0 := d_pos hd
  have := shift_density d (h / d)
    (F := fun z => F (x + z) * Real.exp (h / d * z - h ^ 2 / (2 * d)))
  have q : ∀ z, F (x + z) * Real.exp (h / d * z - h ^ 2 / (2 * d)) =
      Real.exp (-(h ^ 2 / (2 * d))) * (F (x + z) * Real.exp (h / d * z)) := fun z => by
    rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [← integral_const_mul, ← integral_congr_ae (Eventually.of_forall q), ← this, heat]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [mul_assoc, ← Real.exp_add]
  have e1 : h / d * (z + d * (h / d)) - h ^ 2 / (2 * d) + (-(h / d * z) - d * (h / d) ^ 2 / 2) =
      0 := by field_simp; ring
  have e2 : x + h + z = x + (z + d * (h / d)) := by field_simp; ring
  rw [e1, e2]; simp

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {f φ ψ : ℝ → ℝ}

/-- One transition preserves an increasing ratio. -/
lemma tilt_order {l : ℝ} {d : ℝ≥0} (hd : d ≠ 0) (hf : Short f) (hφ : Mild φ) (hψ : Mild ψ)
    (h : ∀ y z, y ≤ z → φ y * ψ z ≤ φ z * ψ y) {x y : ℝ} (hxy : x ≤ y) :
    tilt l d f φ x * tilt l d f ψ y ≤ tilt l d f φ y * tilt l d f ψ x := by
  obtain ⟨t, rfl⟩ : ∃ t, y = x + t := ⟨y - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have hd0 := d_pos hd
  have me : Mild fun z : ℝ => Real.exp (t / d * z) := by
    have : Short fun z : ℝ => z := ⟨1, zero_le_one, fun x y => by simp⟩
    exact this.exp _
  have m1 := (hφ.mul (hf.exp l)).shift x
  have m2 := (hψ.mul (hf.exp l)).shift x
  have a := assoc (ν := gau d) (m1.int d) (m2.int d) ((m1.mul me).int d) ((m2.mul me).int d)
    (fun z w hzw => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hzw (by positivity)))
    fun z w hzw => by
      have := mul_le_mul_of_nonneg_right (h (x + z) (x + w) (by linarith))
        (by positivity : 0 ≤ Real.exp (l * f (x + z)) * Real.exp (l * f (x + w)))
      linarith
  have z1 := heat_exp_pos hf l d x
  have z2 := heat_exp_pos hf l d (x + t)
  have k := Real.exp_pos (-(t ^ 2 / (2 * (d : ℝ))))
  unfold tilt
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (heat d (fun y => Real.exp (l * f y)) (x + t))]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [heat_move hd (fun y => ψ y * Real.exp (l * f y)), heat_move hd (fun y => φ y * Real.exp (l * f y))]
  have := mul_le_mul_of_nonneg_left a k.le
  unfold heat
  linarith

/-- Measurable functions of linear growth. -/
def Grow (φ : ℝ → ℝ) : Prop := Measurable φ ∧ ∃ C, 0 ≤ C ∧ ∀ y, |φ y| ≤ C * (1 + |y|)

lemma Grow.mild (h : Grow φ) : Mild φ := by
  obtain ⟨m, C, hC, hb⟩ := h
  refine ⟨m, C, 1, zero_le_one, fun y => (hb y).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC
  have := Real.add_one_le_exp |y|
  rw [one_mul]; linarith

lemma Grow.bdd (hm : Measurable φ) {C : ℝ} (h : ∀ y, |φ y| ≤ C) : Grow φ :=
  ⟨hm, C, (abs_nonneg _).trans (h 0), fun y => (h y).trans (le_mul_of_one_le_right
    ((abs_nonneg _).trans (h 0)) (by linarith [abs_nonneg y]))⟩

/-- Uniform growth bound for one transition. -/
lemma tilt_grow {l : ℝ} (hl : 0 ≤ l) (d : ℝ≥0) (L : ℝ) : ∃ B, 0 ≤ B ∧
    ∀ f φ : ℝ → ℝ, Lip L f → Measurable φ → ∀ C, 0 ≤ C → (∀ y, |φ y| ≤ C * (1 + |y|)) →
      ∀ x, |tilt l d f φ x| ≤ C * B * (1 + |x|) := by
  have m1 : Mild fun z : ℝ => Real.exp (l * L * |z|) := lip_abs.short.exp _
  have m2 : Mild fun z : ℝ => Real.exp (-(l * L) * |z|) := lip_abs.short.exp _
  have hp : 0 < ∫ z, Real.exp (-(l * L) * |z|) ∂(gau d) := integral_exp_pos (m2.int d)
  have m3 : Mild fun z : ℝ => (1 + |z|) * Real.exp (l * L * |z|) :=
    ((Mild.const 1).add lip_abs.short.mild).mul m1
  set A := ∫ z, (1 + |z|) * Real.exp (l * L * |z|) ∂(gau d) with hA
  set P := ∫ z, Real.exp (-(l * L) * |z|) ∂(gau d) with hP
  have A0 : 0 ≤ A := integral_nonneg fun z => by positivity
  refine ⟨A / P, div_nonneg A0 hp.le, fun f φ hf hm C hC hb x => ?_⟩
  have mφ : Mild φ := Grow.mild ⟨hm, C, hC, hb⟩
  have key : ∀ z, |f (x + z) - f x| ≤ L * |z| := fun z => by simpa using hf (x + z) x
  have hx := Real.exp_pos (l * f x)
  have a1 : |heat d (fun y => φ y * Real.exp (l * f y)) x| ≤
      Real.exp (l * f x) * (C * (1 + |x|) * A) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [hA, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((mφ.mul (hf.short.exp l)).int_shift d x).abs
      (((m3.int d).const_mul _).const_mul _) fun z => ?_
    simp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have e1 : Real.exp (l * f (x + z)) ≤ Real.exp (l * f x) * Real.exp (l * L * |z|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left (abs_le.1 (key z)).2 hl
      linarith
    have e2 : |φ (x + z)| ≤ C * ((1 + |x|) * (1 + |z|)) := (hb _).trans
      (mul_le_mul_of_nonneg_left (by
        have := abs_add_le x z
        nlinarith [abs_nonneg x, abs_nonneg z, mul_nonneg (abs_nonneg x) (abs_nonneg z)]) hC)
    calc _ ≤ C * ((1 + |x|) * (1 + |z|)) * (Real.exp (l * f x) * Real.exp (l * L * |z|)) :=
          mul_le_mul e2 e1 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have a2 : Real.exp (l * f x) * P ≤ heat d (fun y => Real.exp (l * f y)) x := by
    rw [hP, ← integral_const_mul]
    refine integral_mono ((m2.int d).const_mul _) ((hf.short.exp l).int_shift d x) fun z => ?_
    simp only
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (abs_le.1 (key z)).1 hl
    linarith
  have hz := heat_exp_pos hf.short l d x
  unfold tilt
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz]
  refine a1.trans ?_
  have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ C * (A / P) * (1 + |x|))
  refine le_trans (le_of_eq ?_) this
  field_simp

lemma tilt_Grow {l : ℝ} (hl : 0 ≤ l) {d : ℝ≥0} (hd : d ≠ 0) (hf : Short f) (h : Grow φ) :
    Grow (tilt l d f φ) := by
  refine ⟨(tilt_cont hd hf h.mild).measurable, ?_⟩
  obtain ⟨L, hL, hf⟩ := hf
  obtain ⟨m, C, hC, hb⟩ := h
  obtain ⟨B, hB, key⟩ := tilt_grow hl d L
  exact ⟨C * B, by positivity, key f φ hf m C hC hb⟩

lemma pull_Grow (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Short f) (h : Grow φ) (n : ℕ) :
    ∀ k, Grow (pull l d f φ k n) := by
  induction n with
  | zero => exact fun _ => h
  | succ n ih => exact fun k => tilt_Grow (hl k) (hd k) (run_short hl d hf n (k + 1)) (ih (k + 1))

/-- **Order along the motion.** An increasing ratio stays increasing in the starting point. -/
theorem pull_order (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Short f) (hφ : Grow φ)
    (hψ : Grow ψ) (h : ∀ y z, y ≤ z → φ y * ψ z ≤ φ z * ψ y) (n : ℕ) : ∀ k x y, x ≤ y →
      pull l d f φ k n x * pull l d f ψ k n y ≤ pull l d f φ k n y * pull l d f ψ k n x := by
  induction n with
  | zero => exact fun _ => h
  | succ n ih =>
    intro k x y hxy
    exact tilt_order (hd k) (run_short hl d hf n (k + 1)) (pull_Grow hl hd hf hφ n (k + 1)).mild
      (pull_Grow hl hd hf hψ n (k + 1)).mild (ih (k + 1)) hxy

lemma pull_comb (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (hf : Short f) (hφ : Grow φ)
    (hψ : Grow ψ) (a b : ℝ) (n : ℕ) : ∀ k x, pull l d f (fun y => a * φ y + b * ψ y) k n x =
      a * pull l d f φ k n x + b * pull l d f ψ k n x := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro k x
    have hF := run_short hl d hf n (k + 1)
    have m1 := (pull_Grow hl hd hf hφ n (k + 1)).mild
    have m2 := (pull_Grow hl hd hf hψ n (k + 1)).mild
    rw [pull_succ, funext (ih (k + 1)), tilt_add hF ((Mild.const a).mul m1) ((Mild.const b).mul m2),
      tilt_smul, tilt_smul, pull_succ, pull_succ]

lemma pull_const (hl : ∀ k, 0 ≤ l k) (hf : Short f) (a : ℝ) (n : ℕ) :
    ∀ k, pull l d f (fun _ => a) k n = fun _ => a := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro k; ext x
    rw [pull_succ, ih, tilt_const (run_short hl d hf n (k + 1))]

/-- Averages see no single point. -/
lemma pull_point (hd : ∀ k, d k ≠ 0) (a : ℝ) (n k : ℕ) (x : ℝ) :
    pull l d f (fun y => if y = a then 1 else 0) k (n + 1) x = 0 := by
  have zero : ∀ n k, pull l d f (fun y => if y = a then 1 else 0) k (n + 1) = fun _ => 0 := by
    intro n
    induction n with
    | zero =>
      intro k; ext x
      have : NullSingletonClass (gau (d k)) := nullSingletonClass_gaussianReal (hd k)
      rw [pull_succ, tilt, heat]
      simp only [pull]
      rw [integral_eq_zero_of_ae, zero_div]
      filter_upwards [Measure.ae_ne (gau (d k)) (a - x)] with z hz
      rw [if_neg (fun h => hz (by linarith))]; simp
    | succ n ih =>
      intro k; ext x
      rw [pull_succ, ih, tilt, heat]; simp
  rw [zero]

/-- Averages from the reflected starting point. -/
lemma heat_flip (d : ℝ≥0) (F : ℝ → ℝ) (x : ℝ) : heat d F (-x) = heat d (fun y => F (-y)) x := by
  have h1 : (gau d).map (fun z => -z) = gau d := by simp [gau, gaussianReal_map_neg]
  have h2 : ∫ z, F (-x + z) ∂((gau d).map fun z => -z) = ∫ z, F (-x + -z) ∂(gau d) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := gau d) (fun z => F (-x + z))
  rw [h1] at h2
  rw [heat, heat, h2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  congr 1; ring

lemma pull_flip (he : ∀ x, f (-x) = f x) (n : ℕ) : ∀ k x,
    pull l d f φ k n (-x) = pull l d f (fun y => φ (-y)) k n x := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro k x
    have e := run_even (l := l) (d := d) he n (k + 1)
    rw [pull_succ, pull_succ, tilt, tilt, heat_flip, heat_flip]
    simp only [e, ih]

/-- A linear change of the end value shifts the starting point. -/
lemma heat_slide (d : ℝ≥0) (F : ℝ → ℝ) (t x : ℝ) : heat d (fun y => F y * Real.exp (-(t * y))) x =
    Real.exp (-(t * x) + d * t ^ 2 / 2) * heat d F (x - d * t) := by
  have a := shift_density d t (F := fun z => F (x - d * t + z))
  rw [heat, heat, ← a, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  have e1 : x - d * t + (z + d * t) = x + z := by ring
  rw [e1, mul_left_comm, ← Real.exp_add]
  congr 2; ring

theorem run_slide (hl : ∀ k, 0 ≤ l k) (hf : Short f) (φ : ℝ → ℝ) (r : ℝ) (n : ℕ) : ∀ k,
    (∃ c, ∀ y, run l d (fun y => f y - r * y) k n y =
      run l d f k n (y - r * ∑ i ∈ Finset.Ico k (k + n), l i * d i) - r * y + c) ∧
    ∀ y, pull l d (fun y => f y - r * y) φ k n y =
      pull l d f φ k n (y - r * ∑ i ∈ Finset.Ico k (k + n), l i * d i) := by
  induction n with
  | zero => intro k; exact ⟨⟨0, fun y => by simp [run]⟩, fun y => by simp [pull]⟩
  | succ n ih =>
    intro k
    obtain ⟨⟨c, h1⟩, h2⟩ := ih (k + 1)
    have hs : ∑ i ∈ Finset.Ico k (k + (n + 1)), l i * d i =
        l k * d k + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), l i * d i := by
      rw [show k + 1 + n = k + (n + 1) by ring]
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have hF := run_short hl d hf n (k + 1)
    set F := run l d f (k + 1) n
    set P := pull l d f φ (k + 1) n
    set Λ := ∑ i ∈ Finset.Ico (k + 1) (k + 1 + n), l i * d i
    have move : ∀ (H : ℝ → ℝ) x, heat (d k) (fun y => H (y - r * Λ) * Real.exp (-(l k * r * y))) x =
        Real.exp (-(l k * r * x) + d k * (l k * r) ^ 2 / 2) *
          heat (d k) H (x - r * (l k * d k + Λ)) := fun H x => by
      rw [heat_slide (d k) (fun y => H (y - r * Λ)), heat, heat]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; congr 1; ring
    have top : ∀ (Q : ℝ → ℝ) x, heat (d k) (fun y => Q (y - r * Λ) *
        Real.exp (l k * (F (y - r * Λ) - r * y + c))) x =
        Real.exp (l k * c) * (Real.exp (-(l k * r * x) + d k * (l k * r) ^ 2 / 2) *
          heat (d k) (fun y => Q y * Real.exp (l k * F y)) (x - r * (l k * d k + Λ))) := fun Q x => by
      rw [← move, ← heat_smul]
      congr 1; ext y
      have : l k * (F (y - r * Λ) - r * y + c) = l k * c + l k * F (y - r * Λ) + -(l k * r * y) := by
        ring
      rw [this, Real.exp_add, Real.exp_add]; ring
    rw [hs]
    refine ⟨⟨c + d k * l k * r ^ 2 / 2, fun x => ?_⟩, fun x => ?_⟩
    · rw [run_succ, run_succ, funext h1]
      unfold back
      split_ifs with h0
      · have m1 := (hF.mild.int_shift (d k) (x - r * Λ))
        have i0 : Integrable (fun z : ℝ => z) (gau (d k)) := Mild.id.int _
        have i1 : Integrable (fun z : ℝ => -r * z + (-r * x + c)) (gau (d k)) :=
          (i0.const_mul _).add (integrable_const _)
        have e : ∀ z, F (x + z - r * Λ) - r * (x + z) + c = F (x - r * Λ + z) + (-r * z + (-r * x + c)) :=
          fun z => by rw [show x + z - r * Λ = x - r * Λ + z by ring]; ring
        rw [heat]
        simp only [e]
        rw [integral_add m1 i1,
          integral_add (i0.const_mul _) (integrable_const _), integral_const_mul,
          integral_id_gaussianReal, h0, heat]
        simp; ring
      · have a := top (fun _ => 1) x
        simp only [one_mul] at a
        have hp := heat_exp_pos hF (l k) (d k) (x - r * (l k * d k + Λ))
        rw [a, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_mul (Real.exp_pos _).ne'
          hp.ne', Real.log_exp, Real.log_exp]
        field_simp; ring
    · rw [pull_succ, pull_succ, funext h1, funext h2, tilt, tilt, top]
      have a := top (fun _ => 1) x
      simp only [one_mul] at a
      rw [a, mul_div_mul_left _ _ (Real.exp_pos _).ne', mul_div_mul_left _ _ (Real.exp_pos _).ne']

end GaussianRounds
