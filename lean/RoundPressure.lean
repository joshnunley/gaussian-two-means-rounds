import RoundLower
import RoundCool
import RoundMollify
import RoundQuench

/-! Upper bounds for all directions of a Gaussian matrix, from the upper bound for the pressure in
the companion paper on projection pursuit. A nonnegative Lipschitz test that passes a price test at
level `v` has an empirical average of at most `v + ε` in every direction, with probability tending
to one. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped NNReal Topology ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {g : ℝ → ℝ} {L u v : ℝ}

/-- A test of the projection cut at `T`. -/
def cap (g : ℝ → ℝ) (T : ℝ) (x : Joint ℝ 1) : ℝ := min (g (x.snd 0)) T

lemma cap_BL (h : Lip L g) (h0 : ∀ x, 0 ≤ g x) {T : ℝ} (hT : 0 ≤ T) : BL L T (cap g T) where
  lip x y := by
    have a : |x.snd 0 - y.snd 0| ≤ dist x y := by
      have a1 : ‖(x - y).snd 0‖ ≤ ‖(x - y).snd‖ := PiLp.norm_apply_le _ _
      have a2 : ‖(x - y).snd‖ ≤ ‖x - y‖ := by
        have e := WithLp.prod_norm_sq_eq_of_L2 (x - y)
        exact le_of_sq_le_sq (by rw [e]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
      rw [dist_eq_norm]
      exact a1.trans a2
    have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h 1 0)
    have b := (le_abs_self _).trans (h (x.snd 0) (y.snd 0))
    have c := mul_le_mul_of_nonneg_left a hL
    unfold cap
    rcases le_total (g (y.snd 0)) T with k | k
    · rw [min_eq_left k]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right k]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
  bdd x := by
    unfold cap
    rw [abs_of_nonneg (le_min (h0 _) hT)]
    exact min_le_right _ _

/-- One schedule rewards a test by at most its level in a price test, less half the budget. -/
theorem plan_tested (Y : Systems 1 (Measure.dirac (0 : ℝ))) (hL : Lip L g) (h0 : ∀ x, 0 ≤ g x)
    (ht : Tested u g v) {T : ℝ} (hT : 0 ≤ T) : ∃ S : Sched 1, ∀ D : (Y.sys S).Adm,
      (Y.sys S).mean u (cap g T) D.1 - u ^ 2 / 2 * (Y.sys S).cost D.1 ≤ v - u ^ 2 / 2 * S.budget := by
  obtain ⟨β, K, hβ, β1, hK, M, hM, key⟩ := ht
  refine ⟨plan hβ β1 hK, ?_⟩
  rw [plan_budget]
  rintro ⟨D, hDm, hD⟩
  set Z := Y.sys (plan hβ β1 hK)
  set W := sampled hβ β1 hK Z hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have eT : ((K * M : ℕ) : ℝ) / M = K := by push_cast; field_simp
  have lD : MemLp (fun ω => u * D ω 0) 2 (Y.μ (plan hβ β1 hK)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' hD).const_mul u
  have mD : Measurable[W.G (K * M)] fun ω => u * D ω 0 := by
    change Measurable[Z.F (((K * M : ℕ) : ℝ) / M)] _
    rw [eT]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp hDm).const_mul u
  have k1 := key W _ mD lD
  have k2 := sampled_cost (u := u) hβ β1 hK Z hM hD
  have k3 : Z.mean u (cap g T) D ≤ ∫ ω, g (W.pos (K * M) ω + u * D ω 0) ∂(Y.μ (plan hβ β1 hK)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => le_min (h0 _) hT)
      (Walk.short_int hL.short ((Walk.pos_memLp (W := W) le_rfl).add lD))
      (Eventually.of_forall fun ω => (min_le_left _ _).trans (le_of_eq ?_))
    rw [sampled_pos, eT]
    rfl
  simp only
  linarith

/-- Empirical average of a test. -/
def meanOf (g : ℝ → ℝ) {n : ℕ} (Y : Matrix (Fin n) (Fin 1) ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i, g (Y i 0)

/-- Mean square of the projections. -/
lemma energy_le_op {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {q : Matrix (Fin d) (Fin 1) ℝ}
    (hq : qᵀ * q = 1) {C : ℝ} (hX : Op C X) : ∑ i, (X * q) i 0 ^ 2 ≤ C ^ 2 * n := by
  have e : ∀ i, (X * q) i 0 = (qᵀ *ᵥ X i) 0 := fun i => by
    simp [mul_apply, mulVec, dotProduct, mul_comm]
  have a := score_energy hX q
  have b : ‖Projection.Law.vec q‖ ^ 2 = 1 := by
    have c := congrFun (congrFun hq 0) 0
    rw [mul_apply, one_apply_eq] at c
    rw [EuclideanSpace.real_norm_sq_eq, ← c, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Projection.Law.vec, pow_two]
  rw [b, mul_one] at a
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) a
  rw [EuclideanSpace.real_norm_sq_eq, e]
  simp

/-- The average of a test is at most that of the cut test, up to the tail of the second moment. -/
lemma meanOf_le {n d : ℕ} (hL : Lip L g) (h0 : ∀ x, 0 ≤ g x) (X : Matrix (Fin n) (Fin d) ℝ)
    {q : Matrix (Fin d) (Fin 1) ℝ} (hq : qᵀ * q = 1) {C T : ℝ} (hX : Op C X) (hT : 0 < T) :
    meanOf g (X * q) ≤ avg (cap g T) (fun _ => (0 : ℝ)) X q +
      2 * (g 0 ^ 2 + L ^ 2 * C ^ 2) / T := by
  have e : ∀ i, (X * q) i 0 = (qᵀ *ᵥ X i) 0 := fun i => by
    simp [mul_apply, mulVec, dotProduct, mul_comm]
  have en := energy_le_op X hq hX
  have pt : ∀ x : ℝ, g x ≤ min (g x) T + 2 * (g 0 ^ 2 + L ^ 2 * x ^ 2) / T := fun x => by
    have sq : g x ^ 2 ≤ 2 * (g 0 ^ 2 + L ^ 2 * x ^ 2) := by
      have a := hL.growth x
      rw [abs_of_nonneg (h0 x), abs_of_nonneg (h0 0)] at a
      have b := pow_le_pow_left₀ (h0 x) a 2
      have c : (L * |x|) ^ 2 = L ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (g 0 - L * |x|)]
    rcases le_total (g x) T with h | h
    · rw [min_eq_left h]; have : 0 ≤ 2 * (g 0 ^ 2 + L ^ 2 * x ^ 2) / T := by positivity
      linarith
    · rw [min_eq_right h]
      have : g x ≤ 2 * (g 0 ^ 2 + L ^ 2 * x ^ 2) / T := by
        rw [le_div_iff₀ hT]
        refine le_trans ?_ sq
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left h (h0 x)
      linarith
  have av : avg (cap g T) (fun _ => (0 : ℝ)) X q = (n : ℝ)⁻¹ * ∑ i, min (g ((X * q) i 0)) T := by
    unfold avg
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e]; rfl
  rw [av, meanOf]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have s1 : ∑ i, 2 * (g 0 ^ 2 + L ^ 2 * (X * q) i 0 ^ 2) / T ≤
      2 * (g 0 ^ 2 + L ^ 2 * C ^ 2) / T * n := by
    have : ∀ i, 2 * (g 0 ^ 2 + L ^ 2 * (X * q) i 0 ^ 2) / T =
        2 * g 0 ^ 2 / T + 2 * L ^ 2 / T * (X * q) i 0 ^ 2 := fun i => by ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left en (by positivity : 0 ≤ 2 * L ^ 2 / T)
    refine (add_le_add_right this _).trans (le_of_eq ?_)
    ring
  calc (n : ℝ)⁻¹ * ∑ i, g ((X * q) i 0)
      ≤ (n : ℝ)⁻¹ * ∑ i, (min (g ((X * q) i 0)) T + 2 * (g 0 ^ 2 + L ^ 2 * (X * q) i 0 ^ 2) / T) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => pt _) (by positivity)
    _ = (n : ℝ)⁻¹ * ∑ i, min (g ((X * q) i 0)) T +
          (n : ℝ)⁻¹ * ∑ i, 2 * (g 0 ^ 2 + L ^ 2 * (X * q) i 0 ^ 2) / T := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ (n : ℝ)⁻¹ * ∑ i, min (g ((X * q) i 0)) T +
          (n : ℝ)⁻¹ * (2 * (g 0 ^ 2 + L ^ 2 * C ^ 2) / T * n) := by gcongr
    _ = _ := by field_simp

/-- Matrices for which a test has average at least `a` in some direction. -/
def high (g : ℝ → ℝ) (n d : ℕ) (a : ℝ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {X | ∃ q : Matrix (Fin d) (Fin 1) ℝ, qᵀ * q = 1 ∧ a ≤ meanOf g (X * q)}

lemma frames_compact (d : ℕ) : IsCompact {q : Matrix (Fin d) (Fin 1) ℝ | qᵀ * q = 1} := by
  have box : IsCompact (Set.pi univ fun _ : Fin d => Set.pi univ fun _ : Fin 1 => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset box (isClosed_eq (by fun_prop) continuous_const) fun q hq => ?_
  have c := congrFun (congrFun (show qᵀ * q = 1 from hq) 0) 0
  rw [mul_apply, one_apply_eq] at c
  refine mem_univ_pi.2 fun i => mem_univ_pi.2 fun j => ?_
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have a : q i 0 * q i 0 ≤ 1 := by
    rw [← c]
    exact Finset.single_le_sum (f := fun k => q k 0 * q k 0) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 a)

lemma meanOf_cont (hg : Continuous g) {n : ℕ} : Continuous (meanOf g (n := n)) := by
  unfold meanOf; fun_prop

lemma high_closed (hg : Continuous g) (n d : ℕ) (a : ℝ) : IsClosed (high g n d a) := by
  have := isCompact_iff_compactSpace.1 (frames_compact d)
  have c : IsClosed {p : {q : Matrix (Fin d) (Fin 1) ℝ | qᵀ * q = 1} × Matrix (Fin n) (Fin d) ℝ |
      a ≤ meanOf g (p.2 * p.1.1)} :=
    isClosed_le continuous_const ((meanOf_cont hg).comp (by fun_prop))
  have h := isClosedMap_snd_of_compactSpace _ c
  convert h using 1
  ext X
  constructor
  · rintro ⟨q, hq, h⟩; exact ⟨(⟨q, hq⟩, X), h, rfl⟩
  · rintro ⟨⟨⟨q, hq⟩, X'⟩, h, rfl⟩; exact ⟨q, hq, h⟩

/-- The log integral of the companion paper, for a test of the projection alone. -/
lemma lm_logsum {n d : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (X : Fin n → Fin d → ℝ) :
    lm n (sphere d) (avg (fun z : Joint ℝ 1 => f (z.snd 0)) (fun _ => 0) X) =
      (n : ℝ)⁻¹ * logsum f X := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∀ U : Matrix (Fin d) (Fin 1) ℝ,
      (n : ℝ) * avg (fun z : Joint ℝ 1 => f (z.snd 0)) (fun _ => 0) X U = ∑ i, f ((of X * U) i 0) :=
    fun U => by
      rw [avg, ← mul_assoc, mul_inv_cancel₀ n0, one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (of X * U) i 0 = (Uᵀ *ᵥ X i) 0 := by simp [mul_apply, mulVec, dotProduct, mul_comm]
      rw [this]; rfl
  simp only [lm, if_neg n0, e, logsum]

/-- A function of the projection alone, as a test of the companion paper. -/
lemma snd_BL {f : ℝ → ℝ} {L B : ℝ} (h : ∀ x y, |f x - f y| ≤ L * |x - y|) (hb : ∀ x, |f x| ≤ B) :
    BL L B fun z : Joint ℝ 1 => f (z.snd 0) where
  lip x y := by
    have a : |x.snd 0 - y.snd 0| ≤ dist x y := by
      have a1 : ‖(x - y).snd 0‖ ≤ ‖(x - y).snd‖ := PiLp.norm_apply_le _ _
      have a2 : ‖(x - y).snd‖ ≤ ‖x - y‖ := by
        have e := WithLp.prod_norm_sq_eq_of_L2 (x - y)
        exact le_of_sq_le_sq (by rw [e]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
      rw [dist_eq_norm]
      exact a1.trans a2
    have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h 1 0)
    have b := (le_abs_self _).trans (h (x.snd 0) (y.snd 0))
    have c := mul_le_mul_of_nonneg_left a hL
    linarith
  bdd x := hb _

/-- **Upper bound along sequences of large sizes.** At low temperature the log normalizer of a smooth
version of the test bounds its average in every direction. Its mean is bounded by a step path that
nearly has the level of the price test, and it is close to its mean. -/
theorem high_rare (hL : Lip L g) (h0 : ∀ x, 0 ≤ g x) (ht : Tested u g v)
    (hu : 0 < u) {ε : ℝ} (hε : 0 < ε) {n d : ℕ → ℕ} (hn : ∀ k, 0 < n k) (hd : ∀ k, 0 < d k)
    (hl : Tendsto d atTop atTop) (hr : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 (u ^ 2)⁻¹)) :
    Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k)) (high g (n k) (d k) (v + ε)))
      atTop (𝓝 0) := by
  have : ∀ k, NeZero (n k) := fun k => ⟨(hn k).ne'⟩
  set α := (u ^ 2)⁻¹ with hα
  have α0 : 0 < α := by positivity
  have uα : u ^ 2 = α⁻¹ := by rw [hα, inv_inv]
  set K := 2 / α
  set C := opConst K
  have C0 : 0 ≤ C := by unfold C opConst K; positivity
  obtain ⟨T, hT, hCT⟩ : ∃ T : ℝ, 0 < T ∧ 2 * (g 0 ^ 2 + L ^ 2 * C ^ 2) / T ≤ ε / 8 := by
    refine ⟨8 * (2 * (g 0 ^ 2 + L ^ 2 * C ^ 2) + 1) / ε, by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : ε / 8 * (8 * (2 * (g 0 ^ 2 + L ^ 2 * C ^ 2) + 1) / ε) =
        2 * (g 0 ^ 2 + L ^ 2 * C ^ 2) + 1 := by field_simp
    linarith
  -- a smooth version of the cut test
  have g0L : ∀ x y, |min (g x) T - min (g y) T| ≤ L * |x - y| := fun x y =>
    (abs_min_sub_min_le_max _ _ _ _).trans (by
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]; exact hL x y)
  have g0B : ∀ x, |min (g x) T| ≤ T := fun x => by
    rw [abs_of_nonneg (le_min (h0 x) hT.le)]; exact min_le_right _ _
  obtain ⟨p, p1, p2, p3, D, D0, e1, e2, e3, c3, b0, b1, b2, b3, near⟩ :=
    smooth_near g0L g0B (show 0 < ε / 16 by positivity)
  have pL : ∀ x y, |p x - p y| ≤ D * |x - y| := fun x y => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := p) (f' := p1) (C := D)
      (fun z _ => (e1 z).hasDerivWithinAt) (fun z _ => b1 z) (mem_univ y) (mem_univ x)
    exact this
  have hH := snd_BL pL b0
  -- a step path at low temperature
  obtain ⟨Y⟩ := systems_exist 1 (Measure.dirac (0 : ℝ))
  obtain ⟨S, hS⟩ := plan_tested Y hL h0 ht hT.le
  have cool := cooled_path (Y.sys S) α0 uα (cap_BL hL h0 hT.le) hS (show 0 < ε / 8 by positivity)
  set η := ε / (16 * (D * C + 1)) with hη
  have η0 : 0 < η := by positivity
  have η1 : D * C * η ≤ ε / 16 := by
    have : D * C * η = D * C / (D * C + 1) * (ε / 16) := by rw [hη]; field_simp
    rw [this]
    have h1 : D * C / (D * C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  set r := K * (1 : ℕ) * Real.log (1 + 2 * Real.sqrt (1 : ℕ) / η)
  have small : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * r ≤ ε / 16 := by
    have : Tendsto (fun x : ℝ => x * r) (𝓝 0) (𝓝 (0 * r)) := tendsto_id.mul_const r
    rw [zero_mul] at this
    exact nhdsWithin_le_nhds (this.eventually (ge_mem_nhds (by positivity)))
  obtain ⟨x, ⟨⟨q, hq⟩, hxr⟩, hx⟩ := ((cool.and small).and self_mem_nhdsWithin).exists
  have x0 : 0 < x := hx
  set β := x⁻¹ with hβ
  have β0 : 0 < β := inv_pos.2 x0
  have xβ : x * β = 1 := mul_inv_cancel₀ x0.ne'
  set f : ℝ → ℝ := fun t => β * p t with hf
  have sm : Smooth3 f (fun t => β * p1 t) (fun t => β * p2 t) (fun t => β * p3 t) (β * D) := by
    have bd : ∀ (q : ℝ → ℝ), (∀ t, |q t| ≤ D) → ∀ t, |β * q t| ≤ β * D := fun q h t => by
      rw [abs_mul, abs_of_pos β0]; exact mul_le_mul_of_nonneg_left (h t) β0.le
    exact ⟨by positivity, fun t => (e1 t).const_mul β, fun t => (e2 t).const_mul β,
      fun t => (e3 t).const_mul β, continuous_const.mul c3, bd _ b0, bd _ b1, bd _ b2, bd _ b3⟩
  have fc : Continuous f := cont_of sm.d1
  set c := Projection.Law.chain q.steps (fun z : EuclideanSpace ℝ (Fin 1) => f (z 0)) 0
  -- the value of this path
  have hc : q.A / α + c ≤ β * (v + ε / 8 + ε / 16) := by
    have a1 : Projection.Law.value q.steps (Measure.dirac (0 : ℝ)) (fun z => x⁻¹ * cap g T z) =
        Projection.Law.chain q.steps (fun z => x⁻¹ * cap g T (toLp 2 ((0 : ℝ), z))) 0 := by
      rw [Projection.Law.value, integral_dirac]
    have a2 : c ≤ Projection.Law.chain q.steps
        (fun z => x⁻¹ * cap g T (toLp 2 ((0 : ℝ), z))) 0 + β * (ε / 16) := by
      refine Projection.Law.chain_le ((hH.scale β).section (0 : ℝ))
        (((cap_BL hL h0 hT.le).scale x⁻¹).section (0 : ℝ)) q.steps_good fun z => ?_
      have key : ∀ t, β * p t ≤ β * min (g t) T + β * (ε / 16) := fun t => by
        have := mul_le_mul_of_nonneg_left (abs_le.1 (near t)).2 β0.le
        rw [mul_sub] at this
        linarith
      exact key _
    rw [a1] at hq
    set c' := Projection.Law.chain q.steps (fun z => x⁻¹ * cap g T (toLp 2 ((0 : ℝ), z))) 0
    have a3 := mul_le_mul_of_nonneg_left hq β0.le
    rw [← mul_assoc, mul_comm β x, xβ, one_mul] at a3
    have a4 : β * (u ^ 2 / 2 * S.budget + (v - u ^ 2 / 2 * S.budget) + ε / 8) = β * (v + ε / 8) := by ring
    rw [a4] at a3
    linarith
  -- the mean of the log normalizer, per row
  have up := quench_upper sm hn hd hl hr q (show 0 < α * β * (ε / 16) by positivity)
  set W := q.A + α * c + α * β * (ε / 16)
  have hW : W / α ≤ β * (v + ε / 4) := by
    have : W / α = q.A / α + c + β * (ε / 16) := by simp only [W]; field_simp
    rw [this]; linarith
  have lim : Tendsto (fun k => W / ((n k : ℝ) / d k)) atTop (𝓝 (W / α)) :=
    tendsto_const_nhds.div hr α0.ne'
  have ratio := lim.eventually (ge_mem_nhds (show W / α < β * (v + ε / 4 + ε / 16) by nlinarith))
  have n_top : Tendsto (fun k => (n k : ℝ)) atTop atTop := by
    have a : Tendsto (fun k => (n k : ℝ) / d k * d k) atTop atTop :=
      hr.pos_mul_atTop α0 (tendsto_natCast_atTop_atTop.comp hl)
    refine a.congr fun k => ?_
    have : (d k : ℝ) ≠ 0 := by exact_mod_cast (hd k).ne'
    rw [div_mul_cancel₀ _ this]
  have t1 : Tendsto (fun k => ENNReal.ofReal (Real.exp (-(n k : ℝ)))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp n_top)
    rwa [ENNReal.ofReal_zero] at this
  have t2 : Tendsto (fun k => ENNReal.ofReal (3 * (2 * (β * D) + 1) / (β * (ε / 16)) * (√(n k : ℝ))⁻¹))
      atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (((tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp n_top))).const_mul (3 * (2 * (β * D) + 1) / (β * (ε / 16))))
    rwa [mul_zero, ENNReal.ofReal_zero] at this
  have t := t1.add t2
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [up, ratio, dims α0 hr] with k k1 k2 k3
  have n0 : (0 : ℝ) < n k := by exact_mod_cast hn k
  have d0 := k3.1
  set E := ∫ X, logsum f X ∂(gaussMatrix (n k) (d k))
  have kE : E ≤ n k * (β * (v + ε / 4 + ε / 16)) := by
    have a : E ≤ W * d k := (div_le_iff₀ d0).1 k1
    have b : W * d k = W / ((n k : ℝ) / d k) * n k := by field_simp
    rw [b] at a
    refine a.trans ?_
    rw [mul_comm (n k : ℝ)]
    exact mul_le_mul_of_nonneg_right k2 n0.le
  have m1 := op_measure (n := n k) (d := d k) (K := K) (by positivity) k3.2
  have m2 := logsum_near (n := n k) (d := d k) fc sm.b0 (hn k) (show 0 < β * (ε / 16) by positivity)
  refine le_trans (measure_mono (fun X hX => ?_)) ((measure_union_le _ _).trans (add_le_add m1 m2))
  by_contra hw
  have op : Op (opConst K) X := by by_contra h; exact hw (Or.inl h)
  have w2 : logsum f X < E + n k * (β * (ε / 16)) := by
    by_contra h; exact hw (Or.inr (not_lt.1 h))
  obtain ⟨U, hU, hs⟩ := hX
  have a1 := meanOf_le hL h0 X hU op hT
  have a2 : avg (cap g T) (fun _ => (0 : ℝ)) X U ≤
      avg (fun z : Joint ℝ 1 => p (z.snd 0)) (fun _ => (0 : ℝ)) X U + ε / 16 :=
    Projection.Law.avg_le _ _ U fun z => by
      have := (abs_le.1 (near (z.snd 0))).1
      change min (g _) T ≤ _
      linarith
  have a3 := avg_le_lm (mul_nonneg (abs_nonneg β) D0) C0 (hH.scale β) (fun _ => (0 : ℝ)) op (hn k).ne'
    k3.2 (sphere_invariant (hd k)) hU η0
  have a4 : lm (n k) (sphere (d k)) (avg (fun z : Joint ℝ 1 => β * p (z.snd 0)) (fun _ => (0 : ℝ)) X) =
      (n k : ℝ)⁻¹ * logsum f X := lm_logsum (hn k) f X
  have a0 : avg (fun z : Joint ℝ 1 => β * p (z.snd 0)) (fun _ => (0 : ℝ)) X U =
      β * avg (fun z : Joint ℝ 1 => p (z.snd 0)) (fun _ => (0 : ℝ)) X U := avg_mul _ X U β _
  rw [a0, a4, abs_of_pos β0] at a3
  have a5 : (n k : ℝ)⁻¹ * logsum f X < β * (v + ε / 4 + ε / 16) + β * (ε / 16) := by
    rw [inv_mul_lt_iff₀ n0]
    refine w2.trans_le ?_
    rw [mul_add]
    linarith
  have a6 : r ≤ β * (ε / 16) := by
    have := mul_le_mul_of_nonneg_left hxr β0.le
    rwa [← mul_assoc, mul_comm β x, xβ, one_mul] at this
  have a7 : β * D * C * η ≤ β * (ε / 16) := by
    have := mul_le_mul_of_nonneg_left η1 β0.le
    linarith
  have a8 : v + ε ≤ avg (fun z : Joint ℝ 1 => p (z.snd 0)) (fun _ => (0 : ℝ)) X U + ε / 16 + ε / 8 := by
    linarith
  have a9 := mul_le_mul_of_nonneg_left a8 β0.le
  have a10 : 0 < β * ε := by positivity
  change _ ≤ _ + _ + r at a3
  linarith

/-- **Upper bound for a test in every direction**, in probability. -/
theorem test_upper (hL : Lip L g) (h0 : ∀ x, 0 ≤ g x) (ht : Tested u g v)
    (hu : 0 < u) {n d : ℕ → ℕ} (hg : Access.Growing n d u) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k)) (high g (n k) (d k) (v + ε)))
      atTop (𝓝 0) := by
  have ratio : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 (u ^ 2)⁻¹) := by
    have a := (hg.ratio.pow 2).inv₀ (by positivity)
    refine a.congr fun k => ?_
    rw [Real.sq_sqrt (by positivity), inv_div]
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  have ex : ∀ k : ℕ, ∃ j, k ≤ j ∧ 1 ≤ d (s j) := fun k =>
    ((eventually_ge_atTop k).and ((hg.large.comp hs).eventually_ge_atTop 1)).exists
  choose m h1 h3 using ex
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono h1 tendsto_id
  exact ⟨m, high_rare hL h0 ht hu hε (n := fun k => n (s (m k))) (d := fun k => d (s (m k)))
    (fun k => hg.pos _) h3 (hg.large.comp (hs.comp hm)) (ratio.comp (hs.comp hm))⟩

end GaussianRounds

#print axioms GaussianRounds.test_upper
