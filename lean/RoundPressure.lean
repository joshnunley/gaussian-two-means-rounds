import RoundSystem
import RoundLower
import RoundSphere
import RoundUneven
import Mathlib.MeasureTheory.Integral.Indicator

/-! Upper bounds for all directions of a Gaussian matrix, from the pressure formula of the companion
paper on projection pursuit. A nonnegative Lipschitz test that passes a price test at level `v` has
an empirical average of at most `v + ε` in every direction, with probability tending to one. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped NNReal Topology ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

/-- **The pressure formula** of the companion paper on projection pursuit, its Theorem 1, for one
projection and no marks. This statement is a hypothesis here. The free energy of a bounded Lipschitz
test of the projections in a random direction converges almost surely to the variational formula. -/
def PressureFormula : Prop :=
  ∀ (c α : ℝ) (n d : ℕ → ℕ) [∀ k, NeZero (n k)] (σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin 1) ℝ))
    [∀ k, IsProbabilityMeasure (σ k)], 0 < c → (∀ᶠ k : ℕ in atTop, c * k ≤ n k) → 0 < α →
    Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α) → (∀ k, Projection.Rotation.Invariant (σ k)) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ), (∀ k, AEMeasurable (X k) μ) →
      (∀ k, μ.map (X k) = gaussMatrix (n k) (d k)) →
      ∀ (L B : ℝ) (H : Joint ℝ 1 → ℝ), BL L B H → ∀ᵐ ω ∂μ,
        Tendsto (logZ σ H (fun _ _ => 0) fun k => X k ω) atTop
          (𝓝 (formula α (Measure.dirac 0) H))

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

/-- The least reward of a test is at most its level in a price test. -/
theorem reward_le (Y : Systems 1 (Measure.dirac (0 : ℝ))) (hL : Lip L g) (h0 : ∀ x, 0 ≤ g x)
    (ht : Tested u g v) (hv : 0 ≤ v) {T : ℝ} (hT : 0 ≤ T) :
    ⨅ S : Sched 1, Y.reward u (cap g T) S ≤ v := by
  by_cases hb : BddBelow (range fun S : Sched 1 => Y.reward u (cap g T) S)
  swap
  · rw [iInf, Real.sInf_of_not_bddBelow hb]; exact hv
  obtain ⟨β, K, hβ, β1, hK, M, hM, key⟩ := ht
  refine (ciInf_le hb (plan hβ β1 hK)).trans ?_
  have each : ∀ D : (Y.sys (plan hβ β1 hK)).Adm, (Y.sys (plan hβ β1 hK)).mean u (cap g T) D.1 -
      u ^ 2 / 2 * (Y.sys (plan hβ β1 hK)).cost D.1 ≤
        v - u ^ 2 / 2 * ∫ t in (0 : ℝ)..1, 1 / chord β K t := by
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
  have sup := ciSup_le each
  unfold Systems.reward
  rw [plan_budget]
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

/-- Almost sure version along sequences of at least linear growth. -/
theorem high_rare (hP : PressureFormula) (hL : Lip L g) (h0 : ∀ x, 0 ≤ g x) (ht : Tested u g v)
    (hv : 0 ≤ v) (hu : 0 < u) {ε : ℝ} (hε : 0 < ε)
    {n d : ℕ → ℕ} (hn : ∀ k, 0 < n k) (hk : ∀ k, k ≤ n k) (hd : ∀ k, 1 ≤ d k)
    (hr : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 (u ^ 2)⁻¹)) :
    Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k)) (high g (n k) (d k) (v + ε)))
      atTop (𝓝 0) := by
  have : ∀ k, NeZero (n k) := fun k => ⟨(hn k).ne'⟩
  set P : Measure (∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ) :=
    Measure.infinitePi fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k))
  have ev : ∀ k, MeasurePreserving (fun X : ∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ => X k) P
      (Access.Exposure.gmat (Fin (n k)) (Fin (d k))) := fun k => measurePreserving_eval_infinitePi _ k
  have α0 : 0 < (u ^ 2)⁻¹ := by positivity
  have hc : ∀ᶠ k : ℕ in atTop, (1 : ℝ) * k ≤ n k := Eventually.of_forall fun k => by
    rw [one_mul]; exact_mod_cast hk k
  have hX : ∀ k, AEMeasurable (fun X : ∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ => X k) P := fun k =>
    (ev k).measurable.aemeasurable
  have hl : ∀ k, P.map (fun X : ∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ => X k) =
      gaussMatrix (n k) (d k) := fun k => (ev k).map_eq
  obtain ⟨Y⟩ := systems_exist 1 (Measure.dirac (0 : ℝ))
  set C := opConst (2 / (u ^ 2)⁻¹)
  set B := 2 * (g 0 ^ 2 + L ^ 2 * C ^ 2)
  have B0 : 0 ≤ B := by positivity
  obtain ⟨T, hT, hCT⟩ : ∃ T : ℝ, 0 < T ∧ B / T ≤ ε / 3 := by
    refine ⟨3 * (B + 1) / ε, by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : ε / 3 * (3 * (B + 1) / ε) = B + 1 := by field_simp
    linarith
  have m1 := maximum_formula (c := 1) (u := u) one_pos hc α0 hr (by rw [inv_inv])
    (fun k => sphere_invariant (hd k)) (θ := fun _ _ _ => 0) hX hl
    (fun L B H hH => hP 1 _ n d (fun k => sphere (d k)) one_pos hc α0 hr
      (fun k => sphere_invariant (hd k)) _ P _ hX hl L B H hH) Y (cap_BL hL h0 hT.le)
  have hdim : ∀ᶠ k in atTop, (d k : ℝ) ≤ 2 / (u ^ 2)⁻¹ * n k := (dims α0 hr).mono fun k h => h.2
  have m2 := op_sure one_pos hc (by positivity) hdim hX hl
  have lim : ∀ᵐ X ∂P, ∀ᶠ k in atTop, X k ∉ high g (n k) (d k) (v + ε) := by
    filter_upwards [m1, m2] with X h1 h2
    have h3 := h1.eventually (ge_mem_nhds (lt_of_le_of_lt (reward_le Y hL h0 ht hv hT.le)
      (lt_add_of_pos_right v (by positivity : 0 < ε / 3))))
    filter_upwards [h2, h3] with k k2 k3
    rintro ⟨q, hq, hs⟩
    have a1 := meanOf_le hL h0 (X k) hq k2 hT
    have a2 : avg (cap g T) (fun _ => (0 : ℝ)) (X k) q ≤
        top (cap g T) (fun _ _ => (0 : ℝ)) (fun k => X k) k := by
      refine le_ciSup (f := fun U : {U : Matrix (Fin (d k)) (Fin 1) ℝ // Uᵀ * U = 1} =>
        avg (cap g T) (fun _ => (0 : ℝ)) (X k) U.1) ?_ ⟨q, hq⟩
      obtain ⟨-, B, hB⟩ := avg_bdd (d := d k) (cap_BL hL h0 hT.le) (fun _ => (0 : ℝ)) (X k)
      refine ⟨B, ?_⟩
      rintro _ ⟨U, rfl⟩
      exact (abs_le.1 (hB U.1)).2
    linarith
  have key := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (L := atTop)
    (A := ∅) (As := fun k => (fun X : ∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ => X k) ⁻¹'
      high g (n k) (d k) (v + ε)) MeasurableSet.empty
    (fun k => (ev k).measurable (high_closed hL.short.cont _ _ _).measurableSet)
    (lim.mono fun X h => h.mono fun k hk => ⟨fun h => (hk h).elim, fun h => h.elim⟩)
  rw [measure_empty] at key
  refine key.congr fun k => ?_
  exact (ev k).measure_preimage (high_closed hL.short.cont _ _ _).measurableSet.nullMeasurableSet

/-- **Upper bound for a test in every direction**, in probability. -/
theorem test_upper (hP : PressureFormula) (hL : Lip L g) (h0 : ∀ x, 0 ≤ g x) (ht : Tested u g v)
    (hv : 0 ≤ v) (hu : 0 < u) {n d : ℕ → ℕ} (hg : Access.Growing n d u) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => Access.Exposure.gmat (Fin (n k)) (Fin (d k)) (high g (n k) (d k) (v + ε)))
      atTop (𝓝 0) := by
  have ratio : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 (u ^ 2)⁻¹) := by
    have a := (hg.ratio.pow 2).inv₀ (by positivity)
    refine a.congr fun k => ?_
    rw [Real.sq_sqrt (by positivity), inv_div]
  have big : Tendsto n atTop atTop := by
    have a : Tendsto (fun k => (n k : ℝ) / d k * d k) atTop atTop :=
      ratio.pos_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hg.large)
    refine tendsto_natCast_atTop_iff.1 (a.congr' ?_)
    filter_upwards [hg.large.eventually_ge_atTop 1] with k hk
    have : (d k : ℝ) ≠ 0 := by exact_mod_cast (by omega : d k ≠ 0)
    rw [div_mul_cancel₀ _ this]
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  have ex : ∀ k : ℕ, ∃ j, k ≤ j ∧ k ≤ n (s j) ∧ 1 ≤ d (s j) := fun k => by
    obtain ⟨j, h1, h2, h3⟩ := ((eventually_ge_atTop k).and
      (((big.comp hs).eventually_ge_atTop k).and ((hg.large.comp hs).eventually_ge_atTop 1))).exists
    exact ⟨j, h1, h2, h3⟩
  choose m h1 h2 h3 using ex
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono h1 tendsto_id
  exact ⟨m, high_rare hP hL h0 ht hv hu hε (n := fun k => n (s (m k))) (d := fun k => d (s (m k)))
    (fun k => hg.pos _) h2 h3 (ratio.comp (hs.comp hm))⟩

end GaussianRounds

#print axioms GaussianRounds.test_upper
