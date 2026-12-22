import RoundOptimum
import PursuitTrimTail
import PursuitTrimCount

/-! The largest absolute score is exponentially unlikely to exceed its limit, and a small group of
rows seen along any fixed combination costs no more than extra rows. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

/-- Orthonormal combinations of the rows of a Gaussian matrix form a Gaussian matrix. -/
theorem mix_law {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    {A : ι → ι' → ℝ} (hA : ∀ i j, ∑ l, A i l * A j l = if i = j then 1 else 0) :
    MeasurePreserving (fun (X : ι' → κ → ℝ) i => ∑ l, A i l • X l) (gm ι' κ) (gm ι κ) := by
  have hm : Measurable fun (X : ι' → κ → ℝ) i => ∑ l, A i l • X l := by fun_prop
  refine ⟨hm, ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := gm ι' κ) hm.aemeasurable
  refine ext_char fun a => ?_
  rw [integral_map hm.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
  have h : ∀ X : ι' → κ → ℝ, ∑ i, (∑ l, A i l • X l) ⬝ᵥ a i = ∑ l, X l ⬝ᵥ ∑ i, A i l • a i := by
    intro X
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul]
    exact Finset.sum_comm
  simp_rw [h]
  rw [char_gm]
  congr 3
  norm_cast
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ j, ∑ l, A i l * (A j l * (a j ⬝ᵥ a i)) = (if i = j then 1 else 0) * (a j ⬝ᵥ a i) :=
    fun j => by rw [← hA i j, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  simp [e]

/-- Gaussian tails of a Lipschitz function of a matrix. -/
theorem matrix_tails {n d : ℕ} {f : Matrix (Fin n) (Fin d) ℝ → ℝ} {L : ℝ≥0}
    (hf : ∀ X Y, f X ≤ f Y + L * √(∑ i, ∑ j, (X i j - Y i j) ^ 2)) : ∃ e : ℝ, ∀ t : ℝ, 0 ≤ t →
      gmat (Fin n) (Fin d) {X | t ≤ f X - e} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (Real.pi ^ 2 / 4 * L ^ 2)))) ∧
      gmat (Fin n) (Fin d) {X | t ≤ e - f X} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (Real.pi ^ 2 / 4 * L ^ 2)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ : (Fin n → Fin d → ℝ) ≃ᵐ (Fin n → E) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hΦ : (gaussMatrix n d).map Φ = Projection.Law.rows (Fin n) E := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1)
      (f := fun _ x => (toLp 2 x : EuclideanSpace ℝ (Fin d)))
      (hμ := fun _ => by rw [map_pi_eq_stdGaussian]; infer_instance)
      (fun _ => (WithLp.measurable_toLp 2 _).aemeasurable)
    simp_rw [map_pi_eq_stdGaussian] at h
    exact h
  let g (x : PiLp 2 fun _ : Fin n => E) : ℝ := f fun i j => x i j
  have hLip : LipschitzWith L g := LipschitzWith.of_le_add_mul L fun x y => by
    refine (hf (fun i j => x i j) fun i j => y i j).trans (le_of_eq ?_)
    have e : dist x y = √(∑ i, ∑ j, (x i j - y i j) ^ 2) := by
      rw [dist_eq_norm, PiLp.norm_eq_of_L2]
      congr 1
      exact Finset.sum_congr rfl fun i _ => EuclideanSpace.real_norm_sq_eq _
    rw [e]
  have conc := gaussian_concentration hLip
  have hc : ((((Real.pi ^ 2 / 4).toNNReal * L ^ 2 : ℝ≥0)) : ℝ) = Real.pi ^ 2 / 4 * L ^ 2 := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]; simp
  have push {s : Set (PiLp 2 fun _ : Fin n => E)} {b : ℝ}
      (h : (stdGaussian (PiLp 2 fun _ : Fin n => E)).real s ≤ b) :
      gmat (Fin n) (Fin d) {X | toLp 2 (Φ X) ∈ s} ≤ ENNReal.ofReal b := by
    have a : gmat (Fin n) (Fin d) {X | toLp 2 (Φ X) ∈ s} =
        stdGaussian (PiLp 2 fun _ : Fin n => E) s := by
      rw [← rows_law, ← hΦ]
      have h1 := Φ.map_apply (μ := gaussMatrix n d) (toLp 2 ⁻¹' s)
      have h2 := (MeasurableEquiv.toLp 2 (Fin n → E)).map_apply (μ := (gaussMatrix n d).map Φ) s
      exact h1.symm.trans h2.symm
    rw [a, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h
  refine ⟨∫ y, g y ∂(stdGaussian (PiLp 2 fun _ : Fin n => E)), fun t ht => ⟨?_, ?_⟩⟩
  · have h := conc.measure_ge_le ht
    rw [hc] at h
    exact push h
  · have h := conc.neg.measure_ge_le ht
    rw [hc] at h
    refine le_trans (measure_mono fun X hX => ?_) (push h)
    simp only [mem_ofPred_eq, Pi.neg_apply, neg_sub]
    exact hX

/-- The largest absolute score of a direction. -/
def peak {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ⨆ q : {q : Matrix (Fin d) (Fin 1) ℝ // qᵀ * q = 1}, meanOf (fun x => |x|) (X * q.1)

section peak
variable {n d : ℕ}

lemma dot_sq (X : Matrix (Fin n) (Fin d) ℝ) {q : Matrix (Fin d) (Fin 1) ℝ} (hq : qᵀ * q = 1) (i : Fin n) :
    (X * q) i 0 ^ 2 ≤ ∑ j, X i j ^ 2 := by
  have c := congrFun (congrFun hq 0) 0
  rw [mul_apply, one_apply_eq] at c
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => X i j) (fun j => q j 0)
  rw [mul_apply]
  refine this.trans (le_of_eq ?_)
  have e : ∑ j, q j 0 ^ 2 = 1 := by rw [← c]; exact Finset.sum_congr rfl fun j _ => by simp [pow_two]
  rw [e, mul_one]

lemma score_gap (X Y : Matrix (Fin n) (Fin d) ℝ) {q : Matrix (Fin d) (Fin 1) ℝ} (hq : qᵀ * q = 1) :
    meanOf (fun x => |x|) (X * q) ≤ meanOf (fun x => |x|) (Y * q) +
      (√n)⁻¹ * √(∑ i, ∑ j, (X i j - Y i j) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [meanOf]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have a : ∑ i, |(X * q) i 0| ≤ ∑ i, |(Y * q) i 0| + ∑ i, |((X - Y) * q) i 0| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.sub_mul, Matrix.sub_apply]
    have := abs_sub_abs_le_abs_sub ((X * q) i 0) ((Y * q) i 0)
    linarith
  have b : ∑ i, |((X - Y) * q) i 0| ≤ √n * √(∑ i, ∑ j, (X i j - Y i j) ^ 2) := by
    rw [← Real.sqrt_mul hn'.le]
    refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i => |((X - Y) * q) i 0|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hn'.le)
    exact dot_sq (X - Y) hq i
  have e : (n : ℝ)⁻¹ * √n = (√n)⁻¹ := by
    nth_rw 1 [← Real.mul_self_sqrt hn'.le]
    have := (Real.sqrt_pos.2 hn').ne'
    field_simp
  unfold meanOf
  calc _ ≤ (n : ℝ)⁻¹ * (∑ i, |(Y * q) i 0| + √n * √(∑ i, ∑ j, (X i j - Y i j) ^ 2)) := by
        gcongr; exact a.trans (add_le_add_right b _)
    _ = _ := by rw [mul_add, ← mul_assoc, e]

lemma peak_bdd (X : Matrix (Fin n) (Fin d) ℝ) :
    BddAbove (range fun q : {q : Matrix (Fin d) (Fin 1) ℝ // qᵀ * q = 1} =>
      meanOf (fun x => |x|) (X * q.1)) := by
  refine ⟨(√n)⁻¹ * √(∑ i, ∑ j, (X i j - 0) ^ 2), ?_⟩
  rintro _ ⟨q, rfl⟩
  have := score_gap X 0 q.2
  simpa [meanOf] using this

lemma frame_exists (hd : 1 ≤ d) : Nonempty {q : Matrix (Fin d) (Fin 1) ℝ // qᵀ * q = 1} :=
  ⟨⟨_, unit_frame (x := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) (by simp)⟩⟩

lemma peak_lip (hd : 1 ≤ d) (X Y : Matrix (Fin n) (Fin d) ℝ) : peak X ≤ peak Y +
    ((NNReal.sqrt n)⁻¹ : ℝ≥0) * √(∑ i, ∑ j, (X i j - Y i j) ^ 2) := by
  have := frame_exists hd
  refine ciSup_le fun q => (score_gap X Y q.2).trans ?_
  push_cast
  gcongr
  exact le_ciSup (peak_bdd Y) q

lemma high_peak {a : ℝ} : high (fun x => |x|) n d a ⊆ {X | a ≤ peak X} := by
  rintro X ⟨q, hq, h⟩
  exact h.trans (le_ciSup (peak_bdd X) ⟨q, hq⟩)

lemma peak_high (hd : 1 ≤ d) {a : ℝ} : {X | a < peak X} ⊆ high (fun x => |x|) n d a := by
  intro X h
  have := frame_exists hd
  rw [mem_ofPred_eq, peak] at h
  obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup h
  exact ⟨q.1, q.2, hq.le⟩

end peak

variable {u : ℝ} {n d : ℕ → ℕ}

lemma rows_large (hg : Access.Growing n d u) (hu : 0 < u) : Tendsto n atTop atTop := by
  have ratio : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 (u ^ 2)⁻¹) := by
    have a := (hg.ratio.pow 2).inv₀ (by positivity)
    refine a.congr fun k => ?_
    rw [Real.sq_sqrt (by positivity), inv_div]
  have a : Tendsto (fun k => (n k : ℝ) / d k * d k) atTop atTop :=
    ratio.pos_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hg.large)
  refine tendsto_natCast_atTop_iff.1 (a.congr' ?_)
  filter_upwards [hg.large.eventually_ge_atTop 1] with k hk
  have : (d k : ℝ) ≠ 0 := by exact_mod_cast (by omega : d k ≠ 0)
  rw [div_mul_cancel₀ _ this]

/-- **The upper bound for the absolute score fails with exponentially small probability.** -/
theorem high_exp (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u)
    (hd : ∀ k, 1 ≤ d k) {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      gmat (Fin (n k)) (Fin (d k)) (high (fun x => |x|) (n k) (d k) (best u + ε)) ≤
        ENNReal.ofReal (Real.exp (-(c * n k))) := by
  set t := ε / 3 with ht
  have t0 : 0 < t := by positivity
  set c := 2 * t ^ 2 / Real.pi ^ 2 with hc
  have c0 : 0 < c := by positivity
  have rate : ∀ k, -t ^ 2 / (2 * (Real.pi ^ 2 / 4 * (((NNReal.sqrt (n k))⁻¹ : ℝ≥0) : ℝ) ^ 2)) =
      -(c * n k) := fun k => by
    have hn : (0 : ℝ) < n k := by exact_mod_cast hg.pos k
    have : (((NNReal.sqrt (n k))⁻¹ : ℝ≥0) : ℝ) ^ 2 = (n k : ℝ)⁻¹ := by
      push_cast; rw [inv_pow, Real.sq_sqrt hn.le]
    rw [this, hc]; field_simp; ring
  refine ⟨c, c0, ?_⟩
  have small : ∀ᶠ k in atTop, ENNReal.ofReal (Real.exp (-(c * n k))) < 1 / 2 := by
    have a : Tendsto (fun k => Real.exp (-(c * n k))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop.comp (rows_large hg hu)).const_mul_atTop c0)
    have b := ENNReal.tendsto_ofReal a
    rw [ENNReal.ofReal_zero] at b
    exact b.eventually (gt_mem_nhds (by norm_num))
  have up := (absolute_score hP hu hg hd t0).1.eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 / 2 by norm_num))
  filter_upwards [small, up] with k h1 h2
  obtain ⟨e, he⟩ := matrix_tails (peak_lip (n := n k) (hd k))
  have h3 := he t t0.le
  rw [rate] at h3
  have me : e ≤ best u + 2 * t := by
    by_contra hcon
    rw [not_le] at hcon
    have cover : (univ : Set (Matrix (Fin (n k)) (Fin (d k)) ℝ)) ⊆ {X | t ≤ e - peak X} ∪
        high (fun x => |x|) (n k) (d k) (best u + t) := fun X _ => by
      by_cases h : peak X ≤ best u + t
      · left; rw [mem_ofPred_eq]; linarith
      · right; exact peak_high (hd k) (not_le.1 h)
    have m := (measure_mono cover).trans (measure_union_le (μ := gmat (Fin (n k)) (Fin (d k))) _ _)
    rw [measure_univ] at m
    have m2 := ENNReal.add_lt_add (h3.2.trans_lt h1) h2
    rw [ENNReal.add_halves] at m2
    exact absurd (m.trans_lt m2) (lt_irrefl _)
  refine (measure_mono fun X hX => ?_).trans h3.1
  have := high_peak hX
  rw [mem_ofPred_eq] at this ⊢
  linarith

end GaussianRounds

#print axioms GaussianRounds.high_exp
