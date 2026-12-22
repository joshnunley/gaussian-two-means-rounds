import RoundSparse

/-! No small group of rows carries a fixed part of the second moment of a near optimal direction.
The group is compared with extra rows, which can only add to the largest score by a known amount. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

section trade
variable {n m d : ℕ}

/-- Keep the rows in `S` and add one combination of all rows. -/
def pickRows (S : Finset (Fin n)) (v : Fin n → ℝ) : Option S → Fin n → ℝ
  | none => v
  | some i => fun l => if l = i.1 then 1 else 0

/-- Keep the rows in `S` and add the scaled sum of the last `m` rows. -/
def pickMore (S : Finset (Fin n)) (m : ℕ) : Option S → Fin (n + m) → ℝ
  | none => Fin.addCases (fun _ => 0) fun _ => (√m)⁻¹
  | some i => fun l => if l = Fin.castAdd m i.1 then 1 else 0

lemma pickRows_orth {S : Finset (Fin n)} {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1)
    (h0 : ∀ i ∈ S, v i = 0) (i j : Option S) :
    ∑ l, pickRows S v i l * pickRows S v j l = if i = j then 1 else 0 := by
  rcases i with _ | i <;> rcases j with _ | j
  · simpa [pickRows, pow_two] using hv
  · simp [pickRows, h0 _ j.2]
  · simp [pickRows, h0 _ i.2]
  · simp only [pickRows, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : i = j
    · rw [h, if_pos rfl, if_pos rfl]
    · rw [if_neg fun e => h (Subtype.ext e), if_neg fun e => h (Option.some_injective _ e)]

lemma pickMore_orth (S : Finset (Fin n)) (hm : 0 < m) (i j : Option S) :
    ∑ l, pickMore S m i l * pickMore S m j l = if i = j then 1 else 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases i with _ | i <;> rcases j with _ | j
  · rw [Fin.sum_univ_add]
    simp only [pickMore, Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero,
      zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, if_true]
    rw [← mul_inv, Real.mul_self_sqrt hm'.le, mul_inv_cancel₀ hm'.ne']
  · simp [pickMore]
  · simp [pickMore]
  · simp only [pickMore, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : i = j
    · rw [h, if_pos rfl, if_pos rfl]
    · rw [if_neg fun e => h (Subtype.ext (Fin.castAdd_injective _ _ e)),
        if_neg fun e => h (Option.some_injective _ e)]

/-- Matrices whose rows reach a level: absolute values on `S`, a multiple of one more row. -/
def reachSet (S : Finset (Fin n)) (d : ℕ) (s c : ℝ) : Set (Option S → Fin d → ℝ) :=
  {Z | ∃ q : Matrix (Fin d) (Fin 1) ℝ, qᵀ * q = 1 ∧
    c ≤ ∑ i : S, |∑ j, Z (some i) j * q j 0| + s * |∑ j, Z none j * q j 0|}

lemma reachSet_closed (S : Finset (Fin n)) (d : ℕ) (s c : ℝ) : IsClosed (reachSet S d s c) := by
  have := isCompact_iff_compactSpace.1 (frames_compact d)
  have k : IsClosed {p : {q : Matrix (Fin d) (Fin 1) ℝ | qᵀ * q = 1} × (Option S → Fin d → ℝ) |
      c ≤ ∑ i : S, |∑ j, p.2 (some i) j * p.1.1 j 0| + s * |∑ j, p.2 none j * p.1.1 j 0|} := by
    have hq : ∀ j, Continuous fun p : {q : Matrix (Fin d) (Fin 1) ℝ | qᵀ * q = 1} ×
        (Option S → Fin d → ℝ) => p.1.1 j 0 := fun j =>
      (continuous_subtype_val.comp continuous_fst).matrix_elem j 0
    have hZ : ∀ i, Continuous fun p : {q : Matrix (Fin d) (Fin 1) ℝ | qᵀ * q = 1} ×
        (Option S → Fin d → ℝ) => |∑ j, p.2 i j * p.1.1 j 0| := fun i =>
      (continuous_finsetSum _ fun j _ => Continuous.mul (by fun_prop) (hq j)).abs
    exact isClosed_le continuous_const
      ((continuous_finsetSum _ fun i _ => hZ (some i)).add ((hZ none).const_mul s))
  have h := isClosedMap_snd_of_compactSpace _ k
  convert h using 1
  ext Z
  constructor
  · rintro ⟨q, hq, h⟩; exact ⟨(⟨q, hq⟩, Z), h, rfl⟩
  · rintro ⟨⟨⟨q, hq⟩, Z'⟩, h, rfl⟩; exact ⟨q, hq, h⟩

lemma mix_dot {ι ι' : Type*} [Fintype ι'] (A : ι → ι' → ℝ) (X : Matrix ι' (Fin d) ℝ)
    (q : Matrix (Fin d) (Fin 1) ℝ) (i : ι) :
    ∑ j, (∑ l, A i l • X l) j * q j 0 = ∑ l, A i l * (X * q) l 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Extra rows.** The rows in `S` and a combination of the other rows with weight `√m` reach a level
with at most the probability that `m` extra rows allow. -/
theorem trade (S : Finset (Fin n)) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (h0 : ∀ i ∈ S, v i = 0)
    (hm : 0 < m) (a : ℝ) :
    gmat (Fin n) (Fin d) {X | ∃ q : Matrix (Fin d) (Fin 1) ℝ, qᵀ * q = 1 ∧
      a * (n + m : ℕ) ≤ ∑ i ∈ S, |(X * q) i 0| + √m * |∑ i, v i * (X * q) i 0|} ≤
    gmat (Fin (n + m)) (Fin d) (high (fun x => |x|) (n + m) d a) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < (n + m : ℕ) := by positivity
  set E := reachSet S d (√m) (a * (n + m : ℕ))
  have mE : NullMeasurableSet E (gm (Option S) (Fin d)) :=
    (reachSet_closed S d _ _).measurableSet.nullMeasurableSet
  have e1 := (mix_law (κ := Fin d) (pickRows_orth hv h0)).measure_preimage mE
  have e2 := (mix_law (κ := Fin d) (pickMore_orth S hm)).measure_preimage mE
  have s1 : {X : Matrix (Fin n) (Fin d) ℝ | ∃ q : Matrix (Fin d) (Fin 1) ℝ, qᵀ * q = 1 ∧
      a * (n + m : ℕ) ≤ ∑ i ∈ S, |(X * q) i 0| + √m * |∑ i, v i * (X * q) i 0|} ⊆
      (fun (X : Fin n → Fin d → ℝ) i => ∑ l, pickRows S v i l • X l) ⁻¹' E := by
    rintro X ⟨q, hq, h⟩
    refine ⟨q, hq, h.trans (le_of_eq ?_)⟩
    simp only [mix_dot (pickRows S v) X q]
    congr 1
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun i _ => by simp [pickRows]
  have s2 : (fun (X : Fin (n + m) → Fin d → ℝ) i => ∑ l, pickMore S m i l • X l) ⁻¹' E ⊆
      high (fun x => |x|) (n + m) d a := by
    rintro (Y : Matrix (Fin (n + m)) (Fin d) ℝ) ⟨q, hq, h⟩
    refine ⟨q, hq, ?_⟩
    simp only [mix_dot (pickMore S m) Y q] at h
    set Q : Matrix (Fin (n + m)) (Fin 1) ℝ := Y * q
    have h1 : ∑ i : S, |∑ l, pickMore S m (some i) l * Q l 0| ≤ ∑ i : Fin n, |Q (Fin.castAdd m i) 0| := by
      have : ∀ i : S, ∑ l, pickMore S m (some i) l * Q l 0 = Q (Fin.castAdd m i.1) 0 := fun i => by
        simp [pickMore]
      simp only [this]
      rw [Finset.sum_coe_sort S fun i => |Q (Fin.castAdd m i) 0|]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _
    have h2 : √m * |∑ l, pickMore S m none l * Q l 0| ≤ ∑ i : Fin m, |Q (Fin.natAdd n i) 0| := by
      rw [Fin.sum_univ_add]
      simp only [pickMore, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
        zero_add]
      rw [← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hm')), ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.2 hm').ne', one_mul]
      exact Finset.abs_sum_le_sum_abs _ _
    have h3 : a * (n + m : ℕ) ≤ ∑ i, |Q i 0| := by
      rw [Fin.sum_univ_add]; linarith
    unfold meanOf
    rw [inv_mul_eq_div, le_div_iff₀ hN]
    exact h3
  calc _ ≤ _ := measure_mono s1
    _ = _ := e1
    _ = _ := e2.symm
    _ ≤ _ := measure_mono s2

/-- A vector on `T` as a vector on all rows. -/
def spread {T : Finset (Fin n)} (v : EuclideanSpace ℝ T) (i : Fin n) : ℝ :=
  if h : i ∈ T then v ⟨i, h⟩ else 0

lemma spread_dot {T : Finset (Fin n)} (v : EuclideanSpace ℝ T) (y : Fin n → ℝ) :
    ∑ i, spread v i * y i = ∑ i : T, v i * y i := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun i _ hi => by simp [spread, hi],
    ← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun i _ => by simp [spread]

lemma spread_sq {T : Finset (Fin n)} (v : EuclideanSpace ℝ T) : ∑ i, spread v i ^ 2 = ‖v‖ ^ 2 := by
  have := spread_dot v (spread v)
  simp only [← pow_two] at this
  rw [this, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp [spread, pow_two]

/-- A point of a net sees at least half of the length of the scores on `T`. -/
lemma net_sees {T : Finset (Fin n)} {N : Finset (EuclideanSpace ℝ T)}
    (hN : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ T) 1, ∃ y ∈ N, dist x y ≤ 1 / 2)
    {y : Fin n → ℝ} (hy : 0 < ∑ i ∈ T, y i ^ 2) :
    ∃ v ∈ N, √(∑ i ∈ T, y i ^ 2) / 2 ≤ |∑ i, spread v i * y i| := by
  set z : EuclideanSpace ℝ T := toLp 2 fun i => y i
  have e : ‖z‖ ^ 2 = ∑ i ∈ T, y i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort T]
  have r : √(∑ i ∈ T, y i ^ 2) = ‖z‖ := by rw [← e, Real.sqrt_sq (norm_nonneg _)]
  have z0 : 0 < ‖z‖ := by rw [← r]; exact Real.sqrt_pos.2 hy
  obtain ⟨v, hv, h⟩ := hN (‖z‖⁻¹ • z) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z0.ne'])
  refine ⟨v, hv, ?_⟩
  rw [spread_dot, r]
  have d1 : ∑ i : T, v i * y i = Inner.inner ℝ v z := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [z, mul_comm]
  have d2 : Inner.inner ℝ (‖z‖⁻¹ • z) z = ‖z‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
  have d3 : Inner.inner ℝ (‖z‖⁻¹ • z - v) z ≤ 1 / 2 * ‖z‖ :=
    (real_inner_le_norm _ _).trans (by
      rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [inner_sub_left, d2] at d3
  rw [d1]
  refine le_trans ?_ (le_abs_self _)
  linarith

end trade

end GaussianRounds

#print axioms GaussianRounds.trade
#print axioms GaussianRounds.net_sees
