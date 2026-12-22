import RoundMoving
import RoundLaw
import RoundPlaced

/-! Expected squared loss of two centers on an independent standard Gaussian observation. The least
possible value is `d - 2 / π`, and centers with nearly the largest training gain exceed it by
`u ^ 2 + (A - √(2 / π)) ^ 2` up to an error that tends to zero in probability. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

/-- Mean absolute value of a shifted standard Gaussian variable. -/
def fold (t : ℝ) : ℝ := ∫ x, |x - t| ∂(gau 1)

lemma gau_two : MemLp (fun x : ℝ => x) 2 (gau 1) := memLp_id_gaussianReal 2

lemma gau_square : ∫ x, x ^ 2 ∂(gau 1) = 1 := by
  have h : ∫ x, x ∂(gau 1) = 0 := integral_id_gaussianReal
  have a := variance_of_integral_eq_zero (X := fun x : ℝ => x) (μ := gau 1) measurable_id.aemeasurable h
  rw [← a]
  have b : variance id (gaussianReal 0 1) = ((1 : NNReal) : ℝ) := variance_id_gaussianReal
  exact b.trans NNReal.coe_one

lemma fold_int (t : ℝ) : Integrable (fun x => |x - t|) (gau 1) :=
  ((gau_two.integrable (by norm_num)).sub (integrable_const t)).abs

lemma max_int (t : ℝ) : Integrable (fun x => max |x| |t|) (gau 1) :=
  (gau_two.integrable (by norm_num)).abs.sup (integrable_const |t|)

lemma fold_max (t : ℝ) : fold t = ∫ x, max |x| |t| ∂(gau 1) := by
  have s : ∫ x, |x - t| ∂(gau 1) = ∫ x, |x + t| ∂(gau 1) := by
    have e : (gau 1).map (fun x => -x) = gau 1 := by
      unfold gau; rw [gaussianReal_map_neg, neg_zero]
    have a : ∫ x, |x - t| ∂((gau 1).map fun x => -x) = ∫ x, |-x - t| ∂(gau 1) :=
      integral_map measurable_neg.aemeasurable (by fun_prop)
    rw [e] at a
    rw [a]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← abs_neg]; congr 1; ring
  have i2 : Integrable (fun x => |x + t|) (gau 1) := by simpa using fold_int (-t)
  have h : ∫ x, |x - t| + |x + t| ∂(gau 1) = ∫ x, 2 * max |x| |t| ∂(gau 1) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rcases abs_cases x with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases abs_cases t with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases abs_cases (x - t) with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      rcases abs_cases (x + t) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
      rcases max_cases |x| |t| with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith
  rw [integral_add (fold_int t) i2, ← s, integral_const_mul] at h
  unfold fold; linarith

lemma fold_low (t : ℝ) : √(2 / Real.pi) ≤ fold t := by
  rw [← abs_moment, fold_max]
  exact integral_mono (gau_two.integrable (by norm_num)).abs (max_int t) fun x => le_max_left _ _

lemma fold_high (t : ℝ) : fold t ≤ √(2 / Real.pi) + |t| := by
  have i := (gau_two.integrable (by norm_num)).abs
  have a : ∫ x, |x| + |t| ∂(gau 1) = √(2 / Real.pi) + |t| := by
    rw [integral_add i (integrable_const _), abs_moment]; simp
  rw [← a, fold_max]
  exact integral_mono (max_int t) (i.add (integrable_const _)) fun x =>
    max_le (by linarith [abs_nonneg t]) (by linarith [abs_nonneg x])

/-- Integral of the tent of height `T`. -/
lemma tent_area {T : ℝ} (hT : 0 ≤ T) : ∫ x : ℝ, max (T - |x|) 0 = T ^ 2 := by
  rw [integral_comp_abs (f := fun r => max (T - r) 0)]
  have a : ∫ r in Ioi (0 : ℝ), max (T - r) 0 = ∫ r in Ioc 0 T, max (T - r) 0 := by
    have z : ∀ x ∈ Ioi (0 : ℝ) \ Ioc 0 T, max (T - x) 0 = 0 := fun x hx => max_eq_right (by
      by_contra h
      exact hx.2 ⟨hx.1, by linarith [not_le.1 h]⟩)
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self z
  have b : ∫ r in Ioc 0 T, max (T - r) 0 = ∫ r in Ioc 0 T, (T - r) :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx => max_eq_left (sub_nonneg.2 hx.2)
  rw [a, b, ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_sub (by simp) (by simp),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma tent_gau {T : ℝ} (hT : 0 ≤ T) : ∫ x, max (T - |x|) 0 ∂(gau 1) ≤ crest * T ^ 2 := by
  have b : ∀ x, gaussianPDFReal 0 1 x ≤ crest := fun x => by
    rw [gaussianPDFReal, crest, NNReal.coe_one, mul_one]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    rw [neg_div]; exact neg_nonpos.2 (by positivity)
  have c : Continuous fun x : ℝ => max (T - |x|) 0 := by fun_prop
  have i : Integrable fun x : ℝ => max (T - |x|) 0 :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T))
      fun x hx => max_eq_right (by
        by_contra h
        exact hx (abs_le.1 (by linarith [not_le.1 h]))))
  have n : ∀ x : ℝ, 0 ≤ max (T - |x|) 0 := fun x => le_max_right _ _
  have i' : Integrable fun x : ℝ => gaussianPDFReal 0 1 x • max (T - |x|) 0 := by
    refine (i.const_mul crest).mono' ((measurable_gaussianPDFReal 0 1).aestronglyMeasurable.smul
      c.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (n x))]
    exact mul_le_mul_of_nonneg_right (b x) (n x)
  rw [← tent_area hT, ← integral_const_mul]
  unfold gau
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_mono i' (i.const_mul crest) fun x => mul_le_mul_of_nonneg_right (b x) (n x)

/-- **The best two centers of a Gaussian line are symmetric.** -/
theorem fold_sq (t : ℝ) : fold t ^ 2 ≤ t ^ 2 + 2 / Real.pi := by
  have p0 := Real.pi_pos
  set m := √(2 / Real.pi) with hm
  have m0 : 0 < m := by positivity
  have ms : m ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have f0 : 0 ≤ fold t := m0.le.trans (fold_low t)
  have T0 := abs_nonneg t
  rw [← sq_abs t, ← ms]
  set T := |t|
  rcases le_total (T ^ 2) 2 with h | h
  · have cm : crest = m / 2 := by
      have a : 0 < √(2 * Real.pi) := by positivity
      have b := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have c : (crest) ^ 2 = (m / 2) ^ 2 := by
        rw [crest, inv_pow, b, div_pow, ms]; field_simp
      exact (sq_eq_sq₀ crest_pos.le (by positivity)).1 c
    have i := (gau_two.integrable (by norm_num)).abs
    have it : Integrable (fun x : ℝ => max (T - |x|) 0) (gau 1) :=
      ((integrable_const T).sub i).sup (integrable_const 0)
    have a : fold t ≤ m * (1 + T ^ 2 / 2) := by
      have a1 : ∫ x, |x| + max (T - |x|) 0 ∂(gau 1) ≤ m + crest * T ^ 2 := by
        rw [integral_add i it, abs_moment]
        linarith [tent_gau T0]
      rw [fold_max]
      refine (integral_mono (max_int t) (i.add it) fun x => ?_).trans (a1.trans (le_of_eq ?_))
      · change max |x| T ≤ |x| + max (T - |x|) 0
        have h1 := le_max_right (T - |x|) 0
        have h2 := le_max_left (T - |x|) 0
        exact max_le (by linarith) (by linarith)
      · rw [cm]; ring
    have b := pow_le_pow_left₀ f0 a 2
    have c : m ^ 2 * (3 / 2) ≤ 1 := by
      rw [ms, div_mul_eq_mul_div, div_le_one p0]; linarith [Real.pi_gt_three]
    have e : (m * (1 + T ^ 2 / 2)) ^ 2 = m ^ 2 + T ^ 2 * (m ^ 2 * (1 + T ^ 2 / 4)) := by ring
    rw [e] at b
    have g : m ^ 2 * (1 + T ^ 2 / 4) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)) c
      linarith
    have := mul_le_mul_of_nonneg_left g (sq_nonneg T)
    linarith
  · have Tp : 0 < T := by
      rcases T0.lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1] at h; norm_num at h
    have is : Integrable (fun x : ℝ => x ^ 2) (gau 1) := gau_two.integrable_sq
    have a : fold t ≤ T + 1 / (4 * T) := by
      have a1 : ∫ x, T + 1 / (4 * T) * x ^ 2 ∂(gau 1) = T + 1 / (4 * T) := by
        rw [integral_add (integrable_const _) (is.const_mul _), integral_const_mul, gau_square]; simp
      rw [fold_max, ← a1]
      refine integral_mono (max_int t) ((integrable_const _).add (is.const_mul _)) fun x => ?_
      refine max_le ?_ (le_add_of_nonneg_right (by positivity))
      have : |x| - T ≤ 1 / (4 * T) * x ^ 2 := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), ← sq_abs x]
        nlinarith [sq_nonneg (|x| - 2 * T)]
      linarith
    have b := pow_le_pow_left₀ f0 a 2
    have e : (T + 1 / (4 * T)) ^ 2 = T ^ 2 + 1 / 2 + 1 / (16 * T ^ 2) := by field_simp; ring
    have g : 1 / (16 * T ^ 2) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have k : 17 / 32 ≤ m ^ 2 := by
      rw [ms, le_div_iff₀ p0]; linarith [Real.pi_lt_d2]
    rw [e] at b
    linarith

section loss
variable {d : ℕ}

/-- Expected squared loss of two centers on an independent standard Gaussian observation. -/
def testLoss (cp cm : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, min (‖z - cp‖ ^ 2) (‖z - cm‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Least expected loss of two centers. -/
def bestTest (d : ℕ) : ℝ :=
  ⨅ c : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), testLoss c.1 c.2

lemma std_line {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => Inner.inner ℝ q z) = gau 1 := by
  have a := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (innerSL ℝ q)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hq, one_pow,
    Real.toNNReal_one] at a
  exact a

lemma std_two : MemLp (fun z : EuclideanSpace ℝ (Fin d) => z) 2
    (stdGaussian (EuclideanSpace ℝ (Fin d))) := IsGaussian.memLp_two_id

lemma std_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2)
    (stdGaussian (EuclideanSpace ℝ (Fin d))) := std_two.integrable_norm_pow (by norm_num)

lemma gauss_sq : ∫ z, ‖z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
  have one : ∀ i : Fin d, Integrable (fun z : EuclideanSpace ℝ (Fin d) => z i ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ z, z i ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 1 := fun i => by
    have a := std_line (q := EuclideanSpace.single i (1 : ℝ)) (by simp)
    have e : (fun z : EuclideanSpace ℝ (Fin d) => Inner.inner ℝ (EuclideanSpace.single i (1 : ℝ)) z) =
        fun z => z i := by funext z; simp [EuclideanSpace.inner_single_left]
    rw [e] at a
    have m : Measurable fun z : EuclideanSpace ℝ (Fin d) => z i := by fun_prop
    have b := gau_square
    have c : Integrable (fun x : ℝ => x ^ 2) (gau 1) := gau_two.integrable_sq
    rw [← a] at b c
    rw [integral_map m.aemeasurable (by fun_prop)] at b
    exact ⟨(integrable_map_measure (by fun_prop) m.aemeasurable).1 c, b⟩
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ => (one i).1, Finset.sum_congr rfl fun i _ => (one i).2]
  simp

lemma split_min (z b q : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hq : ‖q‖ = 1) :
    min (‖z - (b + ρ • q)‖ ^ 2) (‖z - (b - ρ • q)‖ ^ 2) =
      ‖z‖ ^ 2 - 2 * Inner.inner ℝ b z + (‖b‖ ^ 2 + ρ ^ 2) -
        2 * ρ * |Inner.inner ℝ q z - Inner.inner ℝ q b| := by
  have e1 : z - (b + ρ • q) = (z - b) - ρ • q := by abel
  have e2 : z - (b - ρ • q) = (z - b) + ρ • q := by abel
  have n : ‖ρ • q‖ ^ 2 = ρ ^ 2 := by rw [norm_smul, hq, mul_one, Real.norm_eq_abs, sq_abs]
  have i : Inner.inner ℝ (z - b) (ρ • q) = ρ * (Inner.inner ℝ q z - Inner.inner ℝ q b) := by
    rw [real_inner_smul_right, inner_sub_left, real_inner_comm z q, real_inner_comm b q]
  have s : ‖z - b‖ ^ 2 = ‖z‖ ^ 2 - 2 * Inner.inner ℝ b z + ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [e1, e2, norm_sub_sq_real (z - b), norm_add_sq_real (z - b), n, i, s]
  set y := Inner.inner ℝ q z - Inner.inner ℝ q b
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, min_eq_left (by nlinarith [mul_nonneg hρ h])]; ring
  · rw [abs_of_nonpos h, min_eq_right (by nlinarith [mul_nonneg hρ (neg_nonneg.2 h)])]; ring

/-- Exact expected loss of two centers. -/
theorem test_exact (b q : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hq : ‖q‖ = 1) :
    testLoss (b + ρ • q) (b - ρ • q) = d + ‖b‖ ^ 2 + ρ ^ 2 - 2 * ρ * fold (Inner.inner ℝ q b) := by
  have m : Measurable fun z : EuclideanSpace ℝ (Fin d) => (Inner.inner ℝ q z : ℝ) := by fun_prop
  have L : Integrable (fun z : EuclideanSpace ℝ (Fin d) => (Inner.inner ℝ b z : ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (innerSL ℝ b).integrable_comp (std_two.integrable (by norm_num))
  have L0 : ∫ z, (Inner.inner ℝ b z : ℝ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ b)
  have F := fold_int (Inner.inner ℝ q b)
  have F0 : ∫ z, |Inner.inner ℝ q z - Inner.inner ℝ q b| ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      fold (Inner.inner ℝ q b) := by
    rw [fold, ← std_line hq, integral_map m.aemeasurable (by fun_prop)]
  rw [← std_line hq, integrable_map_measure (by fun_prop) m.aemeasurable] at F
  have F' : Integrable (fun z => |Inner.inner ℝ q z - Inner.inner ℝ q b|)
    (stdGaussian (EuclideanSpace ℝ (Fin d))) := F
  unfold testLoss
  simp only [split_min _ b q hρ hq]
  have i1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2 - 2 * Inner.inner ℝ b z)
    (stdGaussian (EuclideanSpace ℝ (Fin d))) := std_int.sub (L.const_mul 2)
  have i2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2 - 2 * Inner.inner ℝ b z +
    (‖b‖ ^ 2 + ρ ^ 2)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := i1.add (integrable_const _)
  rw [integral_sub i2 (F'.const_mul _), integral_add i1 (integrable_const _), integral_sub std_int (L.const_mul 2), integral_const_mul, integral_const_mul, L0, F0, gauss_sq]
  simp
  ring

lemma centers_line (hd : 1 ≤ d) (cp cm : EuclideanSpace ℝ (Fin d)) :
    ∃ (b q : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 ≤ ρ ∧ ‖q‖ = 1 ∧ cp = b + ρ • q ∧ cm = b - ρ • q := by
  obtain ⟨q, r, r0, hq, hr⟩ : ∃ (q : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 ≤ r ∧ ‖q‖ = 1 ∧
      cp - cm = r • q := by
    by_cases h : cp - cm = 0
    · exact ⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, le_rfl, by simp, by rw [h, zero_smul]⟩
    · have h1 : ‖cp - cm‖ ≠ 0 := norm_ne_zero_iff.2 h
      exact ⟨‖cp - cm‖⁻¹ • (cp - cm), ‖cp - cm‖, norm_nonneg _, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1], by
        rw [smul_smul, mul_inv_cancel₀ h1, one_smul]⟩
  have e : (r / 2) • q = (1 / 2 : ℝ) • (cp - cm) := by rw [hr, smul_smul]; congr 1; ring
  exact ⟨(1 / 2 : ℝ) • (cp + cm), q, r / 2, by positivity, hq, by rw [e]; module, by rw [e]; module⟩

lemma inner_sq_le {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) (b : EuclideanSpace ℝ (Fin d)) :
    (Inner.inner ℝ q b : ℝ) ^ 2 ≤ ‖b‖ ^ 2 := by
  have a := abs_real_inner_le_norm q b
  rw [hq, one_mul] at a
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) a 2

theorem test_low (hd : 1 ≤ d) (cp cm : EuclideanSpace ℝ (Fin d)) : d - 2 / Real.pi ≤ testLoss cp cm := by
  obtain ⟨b, q, ρ, r0, hq, rfl, rfl⟩ := centers_line hd cp cm
  rw [test_exact b q r0 hq]
  have a := fold_sq (Inner.inner ℝ q b)
  have c := inner_sq_le hq b
  nlinarith [sq_nonneg (ρ - fold (Inner.inner ℝ q b))]

/-- **The population optimum.** -/
theorem best_test (hd : 1 ≤ d) : bestTest d = d - 2 / Real.pi := by
  refine le_antisymm ?_ (le_ciInf fun c => test_low hd c.1 c.2)
  set q : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hq : ‖q‖ = 1 := by simp [q]
  set m := √(2 / Real.pi) with hm
  have ms : m ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  refine (ciInf_le ⟨_, by rintro _ ⟨c, rfl⟩; exact test_low hd c.1 c.2⟩ (0 + m • q, 0 - m • q)).trans ?_
  have f : fold 0 = m := by unfold fold; simp only [sub_zero]; exact abs_moment
  simp only
  rw [test_exact 0 q (by positivity) hq, inner_zero_right, f, norm_zero, ← ms]
  exact le_of_eq (by ring)

/-- Excess loss of two centers close to `b₀ ± A q`. -/
lemma excess_near (hd : 1 ≤ d) {cp cm b₀ q : EuclideanSpace ℝ (Fin d)} {A u r δ : ℝ} (hA : 0 < A)
    (hu : 0 < u) (δ1 : δ ≤ 1) (hq : ‖q‖ = 1) (r0 : 0 < r) (hr : cp - cm = r • q)
    (h1 : ‖cp - (b₀ + A • q)‖ ≤ δ) (h2 : ‖cm - (b₀ - A • q)‖ ≤ δ) (h3 : |Inner.inner ℝ q b₀| ≤ δ)
    (h4 : |‖b₀‖ ^ 2 - u ^ 2| ≤ δ) :
    |testLoss cp cm - bestTest d - (u ^ 2 + (A - √(2 / Real.pi)) ^ 2)| ≤ (2 * u + 10 * A + 20) * δ := by
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans h1
  set b := (1 / 2 : ℝ) • (cp + cm) with hb
  set ρ := r / 2 with hρ
  have e0 : ρ • q = (1 / 2 : ℝ) • (cp - cm) := by rw [hr, smul_smul, hρ]; congr 1; ring
  have e1 : cp = b + ρ • q := by rw [e0, hb]; module
  have e2 : cm = b - ρ • q := by rw [e0, hb]; module
  have ρ0 : 0 ≤ ρ := by positivity
  -- the midpoint and the half distance
  have db : ‖b - b₀‖ ≤ δ := by
    have e : b - b₀ = (1 / 2 : ℝ) • ((cp - (b₀ + A • q)) + (cm - (b₀ - A • q))) := by rw [hb]; module
    rw [e, norm_smul]
    have := norm_add_le (cp - (b₀ + A • q)) (cm - (b₀ - A • q))
    norm_num
    linarith
  have dρ : |ρ - A| ≤ δ := by
    have e : (ρ - A) • q = (1 / 2 : ℝ) • ((cp - (b₀ + A • q)) - (cm - (b₀ - A • q))) := by
      rw [sub_smul, e0]; module
    have n : ‖(ρ - A) • q‖ = |ρ - A| := by rw [norm_smul, hq, mul_one, Real.norm_eq_abs]
    rw [← n, e, norm_smul]
    have := norm_sub_le (cp - (b₀ + A • q)) (cm - (b₀ - A • q))
    norm_num
    linarith
  have dq : |Inner.inner ℝ q b| ≤ 2 * δ := by
    have e : (Inner.inner ℝ q b : ℝ) = Inner.inner ℝ q (b - b₀) + Inner.inner ℝ q b₀ := by
      rw [← inner_add_right, sub_add_cancel]
    rw [e]
    have a := abs_real_inner_le_norm q (b - b₀)
    rw [hq, one_mul] at a
    linarith [abs_add_le (Inner.inner ℝ q (b - b₀) : ℝ) (Inner.inner ℝ q b₀)]
  -- squared norm of the midpoint
  have nb₀ : ‖b₀‖ ≤ u + 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := (abs_le.1 h4).2
    nlinarith
  have nb : |‖b‖ ^ 2 - u ^ 2| ≤ (2 * u + 4) * δ := by
    have a : |‖b‖ - ‖b₀‖| ≤ δ := (abs_norm_sub_norm_le _ _).trans db
    have c : |‖b‖ ^ 2 - ‖b₀‖ ^ 2| ≤ δ * (2 * u + 3) := by
      have e : ‖b‖ ^ 2 - ‖b₀‖ ^ 2 = (‖b‖ - ‖b₀‖) * (‖b‖ + ‖b₀‖) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖b‖ + ‖b₀‖)]
      exact mul_le_mul a (by linarith [(abs_le.1 a).2]) (by positivity) δ0
    have e : ‖b‖ ^ 2 - u ^ 2 = (‖b‖ ^ 2 - ‖b₀‖ ^ 2) + (‖b₀‖ ^ 2 - u ^ 2) := by ring
    rw [e]
    linarith [abs_add_le (‖b‖ ^ 2 - ‖b₀‖ ^ 2) (‖b₀‖ ^ 2 - u ^ 2)]
  set m := √(2 / Real.pi) with hm
  have ms : m ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have m0 : 0 ≤ m := Real.sqrt_nonneg _
  have m1 : m ≤ 1 := by
    refine Real.sqrt_le_one.2 ((div_le_one Real.pi_pos).2 Real.two_le_pi)
  set f := fold (Inner.inner ℝ q b)
  have f1 : m ≤ f := fold_low _
  have f2 : f ≤ m + 2 * δ := (fold_high _).trans (by linarith)
  have tl : testLoss cp cm = d + ‖b‖ ^ 2 + ρ ^ 2 - 2 * ρ * f := by
    rw [e1, e2]; exact test_exact b q ρ0 hq
  rw [tl, best_test hd, ← ms]
  have e : (d : ℝ) + ‖b‖ ^ 2 + ρ ^ 2 - 2 * ρ * f - (d - m ^ 2) - (u ^ 2 + (A - m) ^ 2) =
      (‖b‖ ^ 2 - u ^ 2) + (ρ - A) * (ρ + A - 2 * m) - 2 * ρ * (f - m) := by ring
  rw [e]
  have ρ1 : ρ ≤ A + 1 := by linarith [(abs_le.1 dρ).2]
  have t1 : |(ρ - A) * (ρ + A - 2 * m)| ≤ δ * (2 * A + 3) := by
    rw [abs_mul]
    refine mul_le_mul dρ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) δ0
  have t2 : |2 * ρ * (f - m)| ≤ 2 * (A + 1) * (2 * δ) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    refine mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have s1 := abs_sub ((‖b‖ ^ 2 - u ^ 2) + (ρ - A) * (ρ + A - 2 * m)) (2 * ρ * (f - m))
  have s2 := abs_add_le (‖b‖ ^ 2 - u ^ 2) ((ρ - A) * (ρ + A - 2 * m))
  nlinarith

end loss

variable {u : ℝ} {n d : ℕ → ℕ}

/-- **Test loss of centers with nearly the largest gain.** Conditionally on the sample, the expected
squared loss on an independent standard Gaussian observation exceeds the least possible one by
`u ^ 2 + (A - √(2 / π)) ^ 2`, up to an error that tends to zero in probability. -/
theorem test_excess (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ cp cm,
      u ^ 2 + best u ^ 2 - ε ≤ trained (rows X) cp cm ∧
        δ < |testLoss cp cm - bestTest (d k) - (u ^ 2 + (best u - √(2 / Real.pi)) ^ 2)|})
      atTop (𝓝 0) := by
  have A0 : 0 < best u := hu.trans (best_gt hu)
  obtain ⟨ν, hν, -⟩ := limit_law hP hu
  set A := best u with hA
  set C := 2 * u + 10 * A + 20
  have C0 : 0 < C := by positivity
  set β := min 1 (δ / C)
  have β0 : 0 < β := by positivity
  have b1 : C * β ≤ δ := by
    have := min_le_right 1 (δ / C)
    rwa [le_div_iff₀' C0] at this
  obtain ⟨ε, ε0, H⟩ := centers_near hP hu hg hd hν β0
  have lim := H.add (middle_limit hu hg β0)
  rw [add_zero] at lim
  refine ⟨ε, ε0, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun k => (measure_mono ?_).trans (measure_union_le _ _)⟩
  rintro X ⟨cp, cm, hT, far⟩
  by_contra hc
  rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_le] at hc
  obtain ⟨c1, c2⟩ := hc
  have pl : Placed u ν β X cp cm := by
    by_contra h; exact c1 ⟨cp, cm, hT, h⟩
  obtain ⟨q, r, hq, r0, hr, -, p1, p2, p3, -, -⟩ := pl
  exact absurd far (not_lt.2 ((excess_near (hd k) A0 hu (min_le_left _ _) hq r0 hr p1 p2 p3 c2.le).trans b1))

end GaussianRounds

#print axioms GaussianRounds.fold_sq
#print axioms GaussianRounds.best_test
#print axioms GaussianRounds.test_excess
