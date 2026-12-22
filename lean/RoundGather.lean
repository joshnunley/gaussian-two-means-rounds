import RoundTrail
import RoundStay
import RoundFinal

/-! Averages of bounded Lipschitz functions over every near optimal direction of a Gaussian matrix
are close to one number, with probability tending to one. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped NNReal Topology Interval ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

variable {R : ℝ → ℝ} {u : ℝ}

/-- Matrices with a direction within `ε` of the optimum whose average of `ψ` misses `a` by more
than `η`. -/
def Miss (u ε : ℝ) (ψ : ℝ → ℝ) (a η : ℝ) (n d : ℕ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {X | ∃ q : Matrix (Fin d) (Fin 1) ℝ, qᵀ * q = 1 ∧ best u - ε ≤ absScore (X * q) ∧
    η < |meanOf ψ (X * q) - a|}

/-- The numbers around which near optimal averages gather, up to `η`. -/
def Gathers (u ε : ℝ) (ψ : ℝ → ℝ) (a η : ℝ) : Prop := ∀ n d : ℕ → ℕ, Access.Growing n d u →
  Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (Miss u ε ψ a η (n k) (d k))) atTop (𝓝 0)

lemma best_total (h : Best u R) (hu : 0 < u) : total u R = best u := by
  obtain ⟨R₀, h₀, e₀⟩ := exists_best hu
  exact le_antisymm (e₀ ▸ h.2 R₀ h₀.1) (e₀ ▸ h₀.2 R h.1)

lemma best_last (h : Best u R) (hu : 0 < u) : 0 < R 1 :=
  final_pos h hu fun _ h0 h1 => contact_all h hu h0 h1

lemma meanOf_tilted (δ : ℝ) (ψ : ℝ → ℝ) {n : ℕ} (Y : Matrix (Fin n) (Fin 1) ℝ) :
    meanOf (tilted δ ψ) Y = absScore Y + δ * meanOf ψ Y := by
  unfold meanOf tilted absScore
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

lemma meanOf_flip (ψ : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    meanOf (fun x => 1 - ψ x) Y = 1 - meanOf ψ Y := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold meanOf
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_sub, inv_mul_cancel₀ this]

lemma Lip.flip {ψ : ℝ → ℝ} (h : Lip 1 ψ) : Lip 1 fun x => 1 - ψ x := fun x y => by
  have := h x y
  rw [abs_sub_comm] at this
  have e : 1 - ψ x - (1 - ψ y) = ψ y - ψ x := by ring
  simp only [e]; exact this

/-- **Near optimal directions have nearly the same averages.** The common value is an average over
the law of one feedback path pushed away from zero, for all test functions at once. -/
theorem gather (hP : PressureFormula) (h : Best u R) (hu : 0 < u) {η : ℝ} (hη : 0 < η) (K₁ : ℕ) :
    ∃ ε > 0, ∃ K ≥ K₁, 2 ≤ K ∧ ∃ M > 0, ∃ p : ℕ → ℝ → ℝ, (∀ k, Monotone (p k)) ∧
      (∀ k x, |p k x| ≤ 1) ∧ Guided R K M η p ∧ ∀ ψ : ℝ → ℝ, Lip 1 ψ → (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) →
        Gathers u ε ψ (∫ x, ψ (push (R 1) x)
          ∂(trail (fun j => slope R K (j / M)) (mesh (K * M)) p (K * M))) η := by
  obtain ⟨δ, δ0, K, hK₁, hK2, M, hM, p, hp, hpb, gd, key⟩ :=
    tilt_tested h.1 (best_last h hu) u (show 0 < η / 5 by positivity) K₁
  have le5 : η / 5 ≤ η := by linarith
  refine ⟨δ * (η / 5), by positivity, K, hK₁, hK2, M, hM, p, hp, hpb, gd.mono le5, ?_⟩
  intro ψ hψ ψ0 ψ1 n d hg
  set κ := trail (fun j => slope R K (j / M)) (mesh (K * M)) p (K * M)
  have pκ : IsProbabilityMeasure κ := trail_prob (fun k => (hp k).measurable) _
  have k1 := key ψ hψ ψ0 ψ1
  have k2 := key (fun x => 1 - ψ x) hψ.flip (fun x => by linarith [ψ1 x]) fun x => by linarith [ψ0 x]
  have iψ : Integrable (fun x => ψ (push (R 1) x)) κ :=
    Integrable.of_bound (hψ.short.cont.measurable.comp (push_meas _)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (ψ0 _)]; exact ψ1 _)
  rw [integral_sub (integrable_const _) iψ] at k2
  simp only [integral_const, probReal_univ, one_smul] at k2
  rw [best_total h hu] at k1 k2
  set a := ∫ x, ψ (push (R 1) x) ∂κ
  have a0 : 0 ≤ a := integral_nonneg fun x => ψ0 _
  have a1 : a ≤ 1 := by
    have := integral_mono iψ (integrable_const (1 : ℝ)) fun x => ψ1 (push (R 1) x)
    simpa using this
  have A0 : 0 ≤ best u := (hu.trans (best_gt hu)).le
  have nn : ∀ ψ' : ℝ → ℝ, (∀ x, 0 ≤ ψ' x) → ∀ x, 0 ≤ tilted δ ψ' x := fun ψ' h x =>
    add_nonneg (abs_nonneg _) (mul_nonneg δ0.le (h x))
  have t1 := test_upper hP (tilted_lip δ0.le hψ) (nn ψ ψ0) k1 (by positivity) hu hg
    (show 0 < δ * (η / 5) by positivity)
  have t2 := test_upper hP (tilted_lip δ0.le hψ.flip) (nn _ fun x => by linarith [ψ1 x]) k2
    (add_nonneg A0 (mul_nonneg δ0.le (by linarith))) hu hg (show 0 < δ * (η / 5) by positivity)
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t3 (fun _ => bot_le)
    fun k => (measure_mono ?_).trans (measure_union_le _ _)
  rintro X ⟨q, hq, near, miss⟩
  rcases lt_abs.1 miss with b | b
  · refine Or.inl ⟨q, hq, ?_⟩
    rw [meanOf_tilted]
    have := mul_le_mul_of_nonneg_left b.le δ0.le
    linarith
  · refine Or.inr ⟨q, hq, ?_⟩
    rw [meanOf_tilted, meanOf_flip ψ (hg.pos k)]
    have := mul_le_mul_of_nonneg_left b.le δ0.le
    linarith

/-- Shapes with a given limiting ratio exist. -/
lemma growing_exists (hu : 0 < u) : ∃ n d : ℕ → ℕ, Access.Growing n d u ∧ ∀ k, 1 ≤ d k := by
  refine ⟨fun k => k + 1, fun k => ⌈u ^ 2 * (k + 1 : ℕ)⌉₊, ⟨fun k => k.succ_pos, ?_, ?_⟩, fun k => ?_⟩
  · refine tendsto_nat_ceil_atTop.comp ?_
    exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by positivity)
  · have a : Tendsto (fun k : ℕ => (⌈u ^ 2 * ((k + 1 : ℕ) : ℝ)⌉₊ : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop
        (𝓝 (u ^ 2)) :=
      (tendsto_nat_ceil_mul_div_atTop (by positivity : 0 ≤ u ^ 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have b := (Real.continuous_sqrt.tendsto _).comp a
    rwa [Real.sqrt_sq hu.le] at b
  · exact Nat.one_le_ceil_iff.2 (by positivity)

/-- **Two gathering numbers of one function are close.** Near optimal directions exist, and their
average is close to both. -/
theorem meet (hP : PressureFormula) (hu : 0 < u) {ε ε' a a' η η' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    {ψ : ℝ → ℝ} (h : Gathers u ε ψ a η) (h' : Gathers u ε' ψ a' η') : |a - a'| ≤ η + η' := by
  obtain ⟨n, d, hg, hd⟩ := growing_exists hu
  obtain ⟨-, m, P, -, -, hm⟩ := absolute_score hP hu hg hd (lt_min hε hε')
  have t := (hm.add (h n d hg)).add (h' n d hg)
  rw [add_zero, add_zero] at t
  obtain ⟨k, hk⟩ := (t.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by norm_num)).exists
  by_contra hc
  have all : (univ : Set (Matrix (Fin (n k)) (Fin (d k)) ℝ)) ⊆
      {X | absScore (X * (P k).output m () X) < best u - min ε ε' ∨
        min ε ε' < |(n k : ℝ)⁻¹ * ∑ i, (X * (P k).output m () X) i 0|} ∪
      Miss u ε ψ a η (n k) (d k) ∪ Miss u ε' ψ a' η' (n k) (d k) := by
    intro X _
    by_contra hX
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hX
    obtain ⟨⟨⟨x1, -⟩, x2⟩, x3⟩ := hX
    have o : ((P k).output m () X)ᵀ * (P k).output m () X = 1 := (P k).orth _
    set q := (P k).output m () X
    have y2 : |meanOf ψ (X * q) - a| ≤ η := by
      by_contra hy
      exact x2 ⟨q, o, by linarith [min_le_left ε ε'], not_le.1 hy⟩
    have y3 : |meanOf ψ (X * q) - a'| ≤ η' := by
      by_contra hy
      exact x3 ⟨q, o, by linarith [min_le_right ε ε'], not_le.1 hy⟩
    refine hc ?_
    have z1 := abs_le.1 y2
    have z2 := abs_le.1 y3
    rw [abs_le]; constructor <;> linarith
  have one := (measure_mono (μ := gmat (Fin (n k)) (Fin (d k))) all).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  rw [measure_univ] at one
  exact absurd hk (not_lt.2 one)

end GaussianRounds

#print axioms GaussianRounds.gather
#print axioms GaussianRounds.meet
