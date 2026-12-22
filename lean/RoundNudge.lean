import AccessSlim

/-! The directions found by the algorithm of a plan on a typical Gaussian matrix change little
when the matrix changes little in operator norm. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

/-- A bound for the operator norms of a matrix and of its transpose. -/
def Bound {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (c : ℝ) : Prop :=
  (∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) ∧
    ∀ v, (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)

/-- Squared distance of two frames, summed over all entries. -/
def gap {d r : ℕ} (A B : Matrix (Fin d) (Fin r) ℝ) : ℝ := ∑ i, ∑ s, (A i s - B i s) ^ 2

section vectors
variable {κ : Type*} [Fintype κ]

lemma Unit0.le_one {v : κ → ℝ} (h : Unit0 v) : v ⬝ᵥ v ≤ 1 := by
  rcases h with h | h
  · simp [h]
  · exact h.le

variable [DecidableEq κ]

lemma rest_eq (k : ℕ) (v : ℕ → κ → ℝ) (x : κ → ℝ) :
    (1 - ∑ i ∈ Finset.range k, vecMulVec (v i) (v i)) *ᵥ x =
      x - ∑ i ∈ Finset.range k, (v i ⬝ᵥ x) • v i := by
  rw [sub_mulVec, one_mulVec, sum_mulVec]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [vecMulVec_mulVec, op_smul_eq_smul]

/-- Vectors found one after another by orthogonalization are orthogonal. -/
lemma gs_orthogonal {v : ℕ → κ → ℝ} (h : ∀ k, ∃ x, v k = gs k v x) {k l : ℕ} (hl : l ≠ k) :
    v l ⬝ᵥ v k = 0 := by
  have hu : ∀ k, Unit0 (v k) := fun k => by
    obtain ⟨x, hx⟩ := h k
    rw [hx]; exact nrm_unit _
  have key : ∀ k, ∀ l < k, v l ⬝ᵥ v k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro l hl
      obtain ⟨x, hx⟩ := h k
      have e : v l ⬝ᵥ (x - ∑ i ∈ Finset.range k, (v i ⬝ᵥ x) • v i) = 0 := by
        rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single l]
        · rw [dotProduct_smul]
          rcases hu l with h0 | h0
          · simp [h0]
          · rw [h0]; simp
        · intro i hi hil
          have h1 : v l ⬝ᵥ v i = 0 := by
            rcases lt_or_gt_of_ne hil with h2 | h2
            · rw [dotProduct_comm]; exact ih l hl i h2
            · exact ih i (Finset.mem_range.1 hi) l h2
          rw [dotProduct_smul, h1, smul_zero]
        · exact fun h1 => absurd (Finset.mem_range.2 hl) h1
      rw [hx, gs, rest_eq, nrm, dotProduct_smul, e, smul_zero]
  rcases lt_or_gt_of_ne hl with h1 | h1
  · exact key k l h1
  · rw [dotProduct_comm]; exact key l k h1

/-- Orthogonalization ignores combinations of the earlier vectors. -/
lemma gs_shift {v : ℕ → κ → ℝ} (h0 : ∀ i, Unit0 (v i)) (h : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0)
    (k : ℕ) (x : κ → ℝ) (a : ℕ → ℝ) :
    gs k v (x - ∑ i ∈ Finset.range k, a i • v i) = gs k v x := by
  have h1 : ∀ i ∈ Finset.range k, (v i ⬝ᵥ (x - ∑ j ∈ Finset.range k, a j • v j)) • v i =
      (v i ⬝ᵥ x) • v i - a i • v i := by
    intro i hi
    rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single i]
    · rw [dotProduct_smul, sub_smul, smul_eq_mul, mul_smul, (h0 i).smul_self]
    · intro j _ hj
      rw [dotProduct_smul, h i j hj.symm, smul_zero]
    · exact fun h1 => absurd hi h1
  rw [gs, gs, rest_eq, rest_eq, Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  congr 1
  abel

end vectors

section calculus
variable {T : Type*} {l : Filter T} {n : T → ℕ} {a : ∀ t, Fin (n t) → ℝ}

lemma Small.scale (ha : Small l a) {c : T → ℝ} {M : ℝ} (hc : ∀ᶠ t in l, c t ^ 2 ≤ M) :
    Small l fun t => c t • a t := by
  refine small_of_le (f := fun t => M * ip (a t) (a t)) ?_ (by simpa using ha.const_mul M)
  filter_upwards [hc] with t ht
  rw [ip_smul_self]
  exact mul_le_mul_of_nonneg_right ht (ip_nonneg _)

lemma ip_scale {d : ℕ} (hd : 0 < d) (x y : Fin d → ℝ) : ip (√d • x) (√d • y) = x ⬝ᵥ y := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [ip, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc √(d : ℝ),
    Real.mul_self_sqrt hd'.le, ← mul_assoc, inv_mul_cancel₀ hd'.ne', one_mul]

end calculus

namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

section exact
variable {n d : ℕ} (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ)

lemma dirs_unit (k : ℕ) : Unit0 (p.dirs ω M k).2 := by
  rw [dirs_right]; exact nrm_unit _

lemma dirs_unit_left (k : ℕ) : Unit0 (p.dirs ω M k).1 := by
  rw [dirs_left]
  split_ifs
  · exact Or.inl rfl
  · exact nrm_unit _

lemma dirs_orthogonal {k l : ℕ} (h : l ≠ k) : (p.dirs ω M l).2 ⬝ᵥ (p.dirs ω M k).2 = 0 :=
  gs_orthogonal (v := fun k => (p.dirs ω M k).2) (fun k => ⟨_, p.dirs_right ω M k⟩) h

/-- The first directions are coordinate directions. -/
lemma dirs_axis (hd : w ≤ d) {k : ℕ} (hk : k < w) : (p.dirs ω M k).2 = axis d k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 : ∀ l ∈ Finset.range k, ((p.dirs ω M l).2 ⬝ᵥ axis d k) • (p.dirs ω M l).2 = 0 := by
      intro l hl
      have hl' := Finset.mem_range.1 hl
      rw [ih l hl' (by omega), dot_axis (by omega), if_neg (by omega), zero_smul]
    rw [dirs_right, if_pos hk, gs, rest_eq, Finset.sum_eq_zero h1, sub_zero, nrm,
      dot_axis (by omega)]
    simp

/-- A function that is not used gives no direction. -/
lemma dirs_idle {k : ℕ} (hk : ¬p.Active k) : p.dirs ω M k = 0 := by
  unfold Active at hk
  push Not at hk
  have h1 : (p.dirs ω M k).1 = 0 := by
    rw [dirs_left, if_neg (by omega)]
    have h2 : p.rows ω (fun l => M *ᵥ (p.dirs ω M l).2 - √d • (p.dirs ω M l).1) k = 0 := by
      funext a; simp [rows, hk.2]
    rw [h2, gs, mulVec_zero]
    simp [nrm]
  refine Prod.ext h1 ?_
  rw [dirs_right, if_neg (by omega), h1, mulVec_zero, gs, mulVec_zero]
  simp [nrm]

/-- The combination of right directions is orthonormal once all used ones are unit vectors. -/
lemma combine_frame {v : ℕ → Fin d → ℝ} (h0 : ∀ k l, l ≠ k → v l ⬝ᵥ v k = 0)
    (h1 : ∀ k < (m + 1) * w, p.Active k → v k ⬝ᵥ v k = 1) :
    (p.combine v)ᵀ * p.combine v = 1 := by
  rw [← p.frame]
  ext s s'
  rw [Matrix.mul_apply, Matrix.sum_apply]
  have e : ∀ a, (p.combine v)ᵀ s a * p.combine v a s' =
      ∑ k ∈ Finset.range ((m + 1) * w), ∑ l ∈ Finset.range ((m + 1) * w),
        p.c k s * p.c l s' * (v k a * v l a) := by
    intro a
    rw [transpose_apply, combine, combine, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  have e2 : ∀ l, ∑ a, p.c k s * p.c l s' * (v k a * v l a) =
      p.c k s * p.c l s' * (v k ⬝ᵥ v l) := by
    intro l; rw [← Finset.mul_sum]; rfl
  simp only [e2]
  rw [Finset.sum_eq_single k]
  · rw [vecMulVec_apply]
    by_cases hA : p.Active k
    · rw [h1 k (Finset.mem_range.1 hk) hA, mul_one]
    · unfold Active at hA
      push Not at hA
      rw [p.idle k hA.1 hA.2]; simp
  · intro l _ hl
    rw [h0 l k hl.symm, mul_zero]
  · exact fun h => absurd hk h

/-- Combinations of nearby directions are near each other. -/
lemma gap_combine (v v' : ℕ → Fin d → ℝ) : gap (p.combine v) (p.combine v') ≤
    (∑ k ∈ Finset.range ((m + 1) * w), (v k - v' k) ⬝ᵥ (v k - v' k)) *
      ∑ s, ∑ k ∈ Finset.range ((m + 1) * w), p.c k s ^ 2 := by
  have h1 : ∀ i s, (p.combine v i s - p.combine v' i s) ^ 2 ≤
      (∑ k ∈ Finset.range ((m + 1) * w), (v k i - v' k i) ^ 2) *
        ∑ k ∈ Finset.range ((m + 1) * w), p.c k s ^ 2 := by
    intro i s
    rw [combine, combine, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => h1 i s).trans (le_of_eq ?_)
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, sq]

end exact

/-- Row functions computed from any vectors near the Gaussian ones are near the ideal ones. -/
lemma Track.near_rows {n d : ℕ → ℕ} {u : ℝ} {τ : ℕ → ℝ} {ω : ∀ t, Fin (n t) → unitInterval}
    {ξ : ∀ t, ℕ → (Fin (d t) → ℝ) × (Fin (n t) → ℝ)} (h : p.Track u τ ω ξ) {k : ℕ}
    {G : ℕ → ∀ t, Fin (n t) → ℝ}
    (ih : ∀ l < k, p.Active l → Small atTop fun t => G l t - (ξ t l).2) :
    Small atTop fun t => p.rows (ω t) (fun l => G l t) k -
      fun a => p.φ k (data (ω t) (ξ t) a) := by
  classical
  obtain ⟨M, hM⟩ := p.bdd k
  let E : ℕ → ∀ t, Fin (n t) → ℝ := fun l t =>
    if l < k ∧ p.Active l then G l t - (ξ t l).2 else 0
  have hE : ∀ l, Small atTop (E l) := by
    intro l
    by_cases hl : l < k ∧ p.Active l
    · refine (ih l hl.1 hl.2).congr (Eventually.of_forall fun t => ?_)
      simp only [E, if_pos hl]
    · refine small_zero.congr (Eventually.of_forall fun t => ?_)
      simp only [E, if_neg hl]
  have hS : Tendsto (fun t => ∑ l ∈ Finset.range ((m + 1) * w), ip (E l t) (E l t)) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range ((m + 1) * w)) fun l _ => hE l
    simpa using this
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨C, hC, hφ⟩ := uniform_sq (p.cont k) hM (half_pos hε)
  have h2 : ∀ᶠ t in atTop, C * ∑ l ∈ Finset.range ((m + 1) * w), ip (E l t) (E l t) < ε / 2 := by
    have := hS.const_mul C
    rw [mul_zero] at this
    exact this.eventually_lt_const (half_pos hε)
  filter_upwards [h2, h.rows] with t ht hn
  have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ip_nonneg _)]
  refine lt_of_le_of_lt ?_ (show ε / 2 + C * ∑ l ∈ Finset.range ((m + 1) * w),
    ip (E l t) (E l t) < ε by linarith)
  have h3 : ∀ a, ((p.rows (ω t) (fun l => G l t) k -
      fun a => p.φ k (data (ω t) (ξ t) a)) a) ^ 2 ≤
      ε / 2 + C * ∑ l ∈ Finset.range ((m + 1) * w), E l t a ^ 2 := by
    intro a
    set x : Fin ((m + 1) * w) → ℝ := fun l => (ξ t l).2 a with hx
    set y : Fin ((m + 1) * w) → ℝ := fun l => x l + (if l.1 < k / w * w then E l t a else 0) with hy
    have h4 : p.rows (ω t) (fun l => G l t) k a = p.φ k (ω t a, y) := by
      refine p.past k _ _ _ fun l hl hA => ?_
      have hlk := hl.trans_le (block_le w k)
      have hc : l.1 < k ∧ p.Active l := ⟨hlk, hA⟩
      simp only [trim, hy, hx, E, if_pos hl, if_pos hc, Pi.sub_apply]
      ring
    rw [Pi.sub_apply, h4]
    refine (hφ (ω t a) y x).trans ?_
    gcongr
    rw [Finset.sum_range fun l => E l t a ^ 2]
    refine Finset.sum_le_sum fun l _ => ?_
    simp only [hy, add_sub_cancel_left]
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg _
  rw [ip_sum]
  calc (n t : ℝ)⁻¹ * ∑ a, ((p.rows (ω t) (fun l => G l t) k -
        fun a => p.φ k (data (ω t) (ξ t) a)) a) ^ 2 ≤
        (n t : ℝ)⁻¹ * ∑ a, (ε / 2 + C * ∑ l ∈ Finset.range ((m + 1) * w), E l t a ^ 2) := by
          gcongr with a; exact h3 a
    _ = ε / 2 + C * ∑ l ∈ Finset.range ((m + 1) * w), ip (E l t) (E l t) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul, ← Finset.mul_sum,
        Finset.sum_comm]
      congr 1
      simp only [ip_sum]
      rw [← Finset.mul_sum]; ring

end Plan

end Access

#print axioms Access.gs_shift
#print axioms Access.Plan.combine_frame
#print axioms Access.Plan.Track.near_rows
