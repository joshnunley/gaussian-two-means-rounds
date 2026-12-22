import RoundBeside
import AccessTheorems
import PursuitOpSure

/-! The frame returned by the algorithm of a plan on a Gaussian matrix changes little under any
perturbation of small operator norm, outside an event of small probability. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

section bound
variable {n d : ℕ} {A B : Matrix (Fin n) (Fin d) ℝ} {c : ℝ}

/-- A bound for a matrix gives one for its transpose. -/
lemma bound_of (h : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) : Bound A c := by
  refine ⟨h, fun v => ?_⟩
  set y := Aᵀ *ᵥ v with hy
  have h1 : y ⬝ᵥ y = v ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec v, ← mulVec_transpose]
  have h2 : (y ⬝ᵥ y) ^ 2 ≤ (v ⬝ᵥ v) * (c ^ 2 * (y ⬝ᵥ y)) := by
    conv_lhs => rw [h1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h y) (dot_self_nonneg v))
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (A *ᵥ y)
    simpa only [dotProduct, sq] using this
  rcases (dot_self_nonneg y).eq_or_lt with h3 | h3
  · rw [← h3]
    exact mul_nonneg (sq_nonneg _) (dot_self_nonneg v)
  · nlinarith

/-- Combinations of bounded matrices are bounded. -/
lemma Bound.combine (hA : Bound A c) (hB : Bound B c) (a b : ℝ) :
    Bound (a • A + b • B) ((|a| + |b|) * c) := by
  refine bound_of fun v => ?_
  have h1 : ∀ x y : Fin n → ℝ, (a • x + b • y) ⬝ᵥ (a • x + b • y) ≤
      (|a| + |b|) * (|a| * (x ⬝ᵥ x) + |b| * (y ⬝ᵥ y)) := by
    intro x y
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    have e2 : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
    have e3 : a * b * (x i * y i) ≤ |a| * |b| * (|x i| * |y i|) := by
      rw [← abs_mul, ← abs_mul, ← abs_mul]; exact le_abs_self _
    have e4 : 0 ≤ |a| * |b| * (|x i| - |y i|) ^ 2 := by positivity
    have e5 : |x i| ^ 2 = x i ^ 2 := sq_abs _
    have e6 : |y i| ^ 2 = y i ^ 2 := sq_abs _
    have e7 : |a| * |b| * (|x i| - |y i|) ^ 2 =
        |a| * |b| * (x i ^ 2 + y i ^ 2) - 2 * (|a| * |b| * (|x i| * |y i|)) := by
      rw [← e5, ← e6]; ring
    have e8 : (a * x i + b * y i) * (a * x i + b * y i) =
        |a| ^ 2 * x i ^ 2 + |b| ^ 2 * y i ^ 2 + 2 * (a * b * (x i * y i)) := by
      rw [← e1, ← e2]; ring
    rw [e8]
    nlinarith
  rw [add_mulVec, smul_mulVec, smul_mulVec]
  refine (h1 _ _).trans ?_
  have h2 := mul_le_mul_of_nonneg_left (hA.1 v) (abs_nonneg a)
  have h3 := mul_le_mul_of_nonneg_left (hB.1 v) (abs_nonneg b)
  calc _ ≤ (|a| + |b|) * (|a| * (c ^ 2 * (v ⬝ᵥ v)) + |b| * (c ^ 2 * (v ⬝ᵥ v))) := by gcongr
    _ = _ := by ring

/-- The operator bound of the companion library in terms of dot products. -/
lemma bound_op {M : ℝ} (h : Projection.Law.Op M A) : Bound A (M * √n) := by
  refine bound_of fun v => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 v)) 2
  rw [Projection.Law.scores_sq, mul_pow, EuclideanSpace.real_norm_sq_eq] at h1
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · simp only [dotProduct, mulVec, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  · congr 1
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [← sq]

end bound

section gap
variable {d r : ℕ}

lemma gap_comm (A B : Matrix (Fin d) (Fin r) ℝ) : gap A B = gap B A := by
  unfold gap
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

lemma gap_nonneg (A B : Matrix (Fin d) (Fin r) ℝ) : 0 ≤ gap A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frame_size {A : Matrix (Fin d) (Fin r) ℝ} (h : Aᵀ * A = 1) : ∑ i, ∑ s, A i s ^ 2 = r := by
  have h1 := congrArg trace h
  rw [trace_one, Fintype.card_fin] at h1
  rw [← h1, Finset.sum_comm, trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [transpose_apply, sq]

/-- Two orthonormal frames are at bounded distance. -/
lemma gap_le {A B : Matrix (Fin d) (Fin r) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    gap A B ≤ 4 * r := by
  have h1 : gap A B ≤ 2 * ∑ i, ∑ s, A i s ^ 2 + 2 * ∑ i, ∑ s, B i s ^ 2 := by
    simp only [gap, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => ?_
    nlinarith [sq_nonneg (A i s + B i s)]
  rw [frame_size hA, frame_size hB] at h1
  linarith

lemma measurable_gap {α : Type*} [MeasurableSpace α] {f g : α → Matrix (Fin d) (Fin r) ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => gap (f a) (g a) := by
  unfold gap
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun s _ =>
    ((measurable_entry hf i s).sub (measurable_entry hg i s)).pow_const 2

end gap

namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

/-- On good transcripts with typical row data, the frame returned on a nearby matrix is near the
frame returned on the matrix itself, uniformly in the dimensions and in the transcript. -/
theorem output_steady {u : ℝ} (hu : 0 < u) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ n d : ℕ, 0 < n → δ⁻¹ ≤ d → |√(d / n : ℝ) - u| ≤ δ →
      ∀ (ω : Fin n → unitInterval) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)),
      Good (p.machine ω) ((m + 1) * w) δ ξ → p.Typical u δ (data ω ξ) →
      ∀ X Y : Matrix (Fin n) (Fin d) ℝ,
      (∀ k < (m + 1) * w, p.dirs ω X k = (lft (p.machine ω) ξ k, rgt (p.machine ω) ξ k)) →
      (∀ k < (m + 1) * w, X *ᵥ rgt (p.machine ω) ξ k = img (p.machine ω) ξ k) →
      Bound X (C * √n) → Bound (Y - X) (δ * √n) →
      gap (p.finish fun k => (p.dirs ω Y k).2) (p.finish fun k => (p.dirs ω X k).2) ≤ η := by
  by_contra hcon
  push Not at hcon
  let τ : ℕ → ℝ := fun t => ((t : ℝ) + 2)⁻¹
  have h0 : ∀ t, 0 < τ t := fun t => by positivity
  have h1 : ∀ t, τ t < 1 := fun t => inv_lt_one_of_one_lt₀ (by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith)
  choose n d hn hd hr ω ξ hG hT X Y hX hI hC hY hbad using fun t => hcon (τ t) (h0 t) (h1 t)
  have hτ : Tendsto τ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hsq : ∀ {f : ℕ → ℝ} {x : ℝ}, (∀ t, |f t - x| ≤ τ t) → Tendsto f atTop (𝓝 x) := by
    intro f x h
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _) h hτ)
  have H : p.Track u τ ω ξ := by
    refine ⟨hG, hτ, Eventually.of_forall hn, ?_, hsq hr, fun k hk l hl hkl => ?_,
      fun k hk h => ?_⟩
    · refine tendsto_atTop.2 fun D => ?_
      filter_upwards [eventually_ge_atTop D] with t ht
      have h2 := hd t
      simp only [τ, inv_inv] at h2
      have h3 : (D : ℝ) ≤ t := by exact_mod_cast ht
      exact_mod_cast (show (D : ℝ) ≤ d t by linarith)
    · refine hsq fun t => ?_
      rw [sub_zero]
      exact ((hT t).1 k hk l hl hkl).le
    · exact hsq fun t => ((hT t).2.1 k hk h).le
  have K : p.Beside u C τ ω ξ X Y := ⟨H, hu, hX, hI, hC, hY⟩
  obtain ⟨t, h2⟩ := (K.frames_near.eventually_lt_const hη).exists
  exact absurd h2 (not_lt.2 (hbad t).le)

/-- For fixed seeds and a fixed perturbation, a large change of the frame needs a bad transcript,
untypical row data, or a matrix of large operator norm. -/
lemma change_le {n d : ℕ} (ω : Fin n → unitInterval) {u C δ δ' η : ℝ}
    (hout : ∀ ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ), Good (p.machine ω) ((m + 1) * w) δ ξ →
      p.Typical u δ' (data ω ξ) → ∀ X Y : Matrix (Fin n) (Fin d) ℝ,
      (∀ k < (m + 1) * w, p.dirs ω X k = (lft (p.machine ω) ξ k, rgt (p.machine ω) ξ k)) →
      (∀ k < (m + 1) * w, X *ᵥ rgt (p.machine ω) ξ k = img (p.machine ω) ξ k) →
      Bound X (C * √n) → Bound (Y - X) (δ * √n) →
      gap (p.finish fun k => (p.dirs ω Y k).2) (p.finish fun k => (p.dirs ω X k).2) ≤ η)
    {F : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ} (hF : Measurable F)
    (hb : ∀ X, Bound X (C * √n) → Bound (F X - X) (δ * √n)) :
    gmat (Fin n) (Fin d) {X | η < gap (p.finish fun k => (p.dirs ω (F X) k).2)
        (p.finish fun k => (p.dirs ω X k).2)} ≤
      noise (Fin n) (Fin d) {ξ | ¬Good (p.machine ω) ((m + 1) * w) δ ξ} +
        noise (Fin n) (Fin d) {ξ | ¬p.Typical u δ' (data ω ξ)} +
        gmat (Fin n) (Fin d) {X | ¬Bound X (C * √n)} := by
  set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
  set N := (m + 1) * w with hN
  have hD : Measurable fun X : Matrix (Fin n) (Fin d) ℝ => p.finish fun k => (p.dirs ω X k).2 :=
    p.measurable_finish fun k => measurable_snd.comp (p.measurable_dirs ω k)
  have hE : MeasurableSet {X | η < gap (p.finish fun k => (p.dirs ω (F X) k).2)
      (p.finish fun k => (p.dirs ω X k).2)} :=
    measurableSet_lt measurable_const (measurable_gap (hD.comp hF) hD)
  have hfill : Measurable fun x : (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) × Matrix (Fin n) (Fin d) ℝ =>
      fill (sim q x.1 N) x.2 := by fun_prop
  have h1 : gmat (Fin n) (Fin d) = ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))).map
      fun x => fill (sim q x.1 N) x.2 := by
    have h := congrArg (Measure.map Prod.snd) (run_joint q N)
    rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_map measurable_snd
      (by fun_prop)] at h
    exact (Measure.map_id (μ := gmat (Fin n) (Fin d))).symm.trans h
  have h2 : ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d)))
      ((fun x => fill (sim q x.1 N) x.2) ⁻¹' {X | ¬Bound X (C * √n)}) ≤
        gmat (Fin n) (Fin d) {X | ¬Bound X (C * √n)} := by
    conv_rhs => rw [h1]
    exact Measure.le_map_apply hfill.aemeasurable _
  conv_lhs => rw [h1]
  rw [Measure.map_apply hfill hE]
  calc _ ≤ ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d)))
        ((({ξ | ¬Good q N δ ξ} ∪ {ξ | ¬p.Typical u δ' (data ω ξ)}) ×ˢ Set.univ) ∪
          (fun x => fill (sim q x.1 N) x.2) ⁻¹' {X | ¬Bound X (C * √n)}) := by
        refine measure_mono fun x hx => ?_
        by_contra hcon
        simp only [Set.mem_union, not_or, Set.mem_prod, Set.mem_univ, and_true] at hcon
        obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
        have hG : Good q N δ x.1 := not_not.1 c1
        have hT : p.Typical u δ' (data ω x.1) := not_not.1 c2
        have hB : Bound (fill (sim q x.1 N) x.2) (C * √n) := not_not.1 c3
        have hx' : η < gap (p.finish fun k => (p.dirs ω (F (fill (sim q x.1 N) x.2)) k).2)
          (p.finish fun k => (p.dirs ω (fill (sim q x.1 N) x.2) k).2) := hx
        refine absurd hx' (not_lt.2 (hout x.1 hG hT _ _ (fun k hk => ?_) (fun k hk => ?_) hB
          (hb _ hB)))
        · exact p.dirs_eq ω x.1 k _ fun i hi => fits_fill _ x.1 (by omega) x.2
        · have h3 := (fits_fill q x.1 (le_refl N) x.2).right (C_rgt q x.1 hk)
          rwa [K_rgt q x.1 hk, img_unit] at h3
    _ ≤ ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d)))
          (({ξ | ¬Good q N δ ξ} ∪ {ξ | ¬p.Typical u δ' (data ω ξ)}) ×ˢ Set.univ) +
        ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d)))
          ((fun x => fill (sim q x.1 N) x.2) ⁻¹' {X | ¬Bound X (C * √n)}) := measure_union_le _ _
    _ ≤ _ := by
        rw [Measure.prod_prod, measure_univ, mul_one]
        exact add_le_add (measure_union_le _ _) h2

end Plan

end Access

#print axioms Access.Plan.output_steady
#print axioms Access.Plan.change_le
