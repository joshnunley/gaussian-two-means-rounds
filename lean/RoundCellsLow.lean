import RoundPaced

/-! Both losses of a set of cuts along the optimal price, bounded below through the number of cells. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

/-- One step of the constraint. -/
lemma pay_node (h : Best u R) (h1 : 0 < R 1) {n i : ℕ} (hi : i < n) :
    u ^ 2 / n * (1 / rat R n i) ^ 2 ≤ pay u R (node n (i + 1)) - pay u R (node n i) ∧
      pay u R (node n (i + 1)) - pay u R (node n i) ≤ u ^ 2 / R 1 ^ 2 / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have mm := node_mono n i.le_succ
  have len : node n (i + 1) - node n i = 1 / n := by
    rw [node_of_le hi.le, node_of_le hi]; push_cast; ring
  constructor
  · obtain ⟨e, j⟩ := pay_sub h (node_mem n i) (node_mem n (i + 1))
    have a : u ^ 2 / n * (1 / rat R n i) ^ 2 = ∫ _ in node n i..node n (i + 1), u ^ 2 / rat R n i ^ 2 := by
      rw [intervalIntegral.integral_const, len, smul_eq_mul]; ring
    rw [e, a]
    refine intervalIntegral.integral_mono_on mm (by simp) j fun r hr => ?_
    have r0 : r ∈ Icc (0 : ℝ) 1 := ⟨(node_mem n i).1.trans hr.1, hr.2.trans (node_mem n (i + 1)).2⟩
    have b1 := h.1.toCone.anti (node_mem n i) r0 hr.1
    have b2 := (low_price h.1 h1 r0).2
    unfold rat
    gcongr
  · have a := pay_lip h h1 (node_mem n i).1 mm (node_mem n (i + 1)).2
    rw [len] at a
    exact a.trans (le_of_eq (by ring))

section walk
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {W : Walk μ n (mesh n)} {P : Finset ℕ} {S T : Ω → ℝ}

/-- **Lower bound through the number of cells** before the cut `m`. The sign `T` follows the
constraint up to `ε`, the sign `S` agrees with it up to a small event, and the reciprocal price varies
by at most `ρ` on each cell. -/
theorem cells_lower (h : Best u R) (h1 : 0 < R 1) (hn : 0 < n) (hP0 : 0 ∈ P) (hPn : n ∈ P) {m : ℕ}
    (hm : m ∈ P) (hmn : m ≤ n) {C : ℕ} (hC : (P.filter (· < m)).card ≤ C) (hS : W.Sign S)
    (hT : W.Sign T) {ε ρ θ : ℝ} (hε : ∀ k ≤ m, |W.Gam T k - pay u R (node n k)| ≤ ε)
    (hρ : ∀ i < m, rat R n (bef P i) - rat R n (aft P n i) ≤ ρ) (ρ0 : 0 ≤ ρ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) :
    (1 - θ) * (u ^ 2 / n * (∑ i ∈ Finset.range m, 1 / rat R n (bef P i) *
      √(rat R n i - rat R n (i + 1))) ^ 2) ≤ C * (cells u R P n (W.Gam S) +
        ρ / θ * (4 * μ.real {ω | S ω ≠ T ω}) + 4 * R 0 * ε + R 0 * (u ^ 2 / R 1 ^ 2 / n)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have R0 : 0 < R 0 := (low_price h.1 h1 (left_mem_Icc.2 zero_le_one)).2
  have ra : ∀ {i j : ℕ}, i ≤ j → rat R n j ≤ rat R n i := fun hij => rat_anti h.1 n hij
  have rp : ∀ i, 0 < rat R n i := fun i => (rat_pos h.1 h1 n i).2
  have aftm : ∀ i < n, i + 1 ≤ aft P n i := fun i hi => (aft_spec hPn hi).2
  set r : ℕ → ℝ := fun i => rat R n (i + 1) - rat R n (aft P n i) with hr
  have r0 : ∀ i, 0 ≤ r i := fun i => by
    by_cases hi : i < n
    · exact sub_nonneg.2 (ra (aftm i hi))
    · have : aft P n i = n := by simp [aft, hi]
      simp only [r, this]
      rw [rat, rat, node_end hn, node_big hn (by omega), sub_self]
  have rR : ∀ i, |r i| ≤ R 0 := fun i => by
    rw [abs_of_nonneg (r0 i)]
    simp only [r]
    linarith [rat_le h.1 n (i + 1), rp (aft P n i)]
  -- restriction to the first cells
  have dG : ∀ i, 0 ≤ W.Gam S (i + 1) - W.Gam S i := fun i =>
    sub_nonneg.2 (Walk.Gam_mono hS i.le_succ)
  have s1 : u ^ 2 / n * ∑ i ∈ Finset.range m, (1 / rat R n i - 1 / rat R n (bef P i)) +
      ∑ i ∈ Finset.range m, r i * (W.Gam S (i + 1) - W.Gam S i) ≤ cells u R P n (W.Gam S) := by
    have sub : Finset.range m ⊆ Finset.range n := Finset.range_mono hmn
    refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg sub
      fun i _ _ => sub_nonneg.2 (inv_rat h.1 h1 n (bef_le P i))) (by positivity))
      (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => mul_nonneg (r0 i) (dG i))
  -- from one sign to the other
  have s2 := switch hS hT (r := r) (ρ := ρ) (θ := θ) (m := m) (fun i hi => ⟨r0 i, by
    have := ra ((bef_le P i).trans i.le_succ)
    simp only [r]; linarith [hρ i hi]⟩) ρ0 hθ
  -- from its predictions to the constraint
  have var : ∑ i ∈ Finset.range m, |r (i + 1) - r i| ≤ 2 * R 0 := by
    have a : ∀ i ∈ Finset.range m, |r (i + 1) - r i| ≤ (rat R n (i + 1) - rat R n (i + 1 + 1)) +
        (rat R n (aft P n i) - rat R n (aft P n (i + 1))) := fun i _ => by
      have b1 := ra (i + 1).le_succ
      have b2 := ra (aft_mono hPn i)
      simp only [r]
      rw [abs_le]
      constructor <;> linarith
    refine (Finset.sum_le_sum a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun i => rat R n (i + 1)),
      Finset.sum_range_sub' (fun i => rat R n (aft P n i))]
    linarith [rat_le h.1 n (0 + 1), rat_le h.1 n (aft P n 0), rp (m + 1), rp (aft P n m)]
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 (Nat.zero_le _))
  have s3 := cells_small (r := r) (g := fun k => W.Gam T k - pay u R (node n k)) (m := m) hε
  have s3' : ∑ i ∈ Finset.range m, r i * (pay u R (node n (i + 1)) - pay u R (node n i)) - 4 * R 0 * ε ≤
      ∑ i ∈ Finset.range m, r i * (W.Gam T (i + 1) - W.Gam T i) := by
    have a := (abs_le.1 (s3.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (rR m) (rR 0)) var) ε0))).1
    have b : ∑ i ∈ Finset.range m, r i * (W.Gam T (i + 1) - pay u R (node n (i + 1)) -
        (W.Gam T i - pay u R (node n i))) = ∑ i ∈ Finset.range m, r i * (W.Gam T (i + 1) - W.Gam T i) -
          ∑ i ∈ Finset.range m, r i * (pay u R (node n (i + 1)) - pay u R (node n i)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [b] at a
    linarith
  -- the constraint
  have s4 : ∑ i ∈ Finset.range m, (rat R n i - rat R n (aft P n i)) *
      (u ^ 2 / n * (1 / rat R n i) ^ 2) - R 0 * (u ^ 2 / R 1 ^ 2 / n) ≤
        ∑ i ∈ Finset.range m, r i * (pay u R (node n (i + 1)) - pay u R (node n i)) := by
    have a : ∀ i ∈ Finset.range m, (rat R n i - rat R n (aft P n i)) *
        (u ^ 2 / n * (1 / rat R n i) ^ 2) ≤
          r i * (pay u R (node n (i + 1)) - pay u R (node n i)) +
            (rat R n i - rat R n (i + 1)) * (u ^ 2 / R 1 ^ 2 / n) := fun i hi => by
      have hi' := (Finset.mem_range.1 hi).trans_le hmn
      obtain ⟨p1, p2⟩ := pay_node h h1 hi'
      have b1 := mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 (ra ((Nat.le_succ i).trans (aftm i hi'))))
      have b2 := mul_le_mul_of_nonneg_left p2 (sub_nonneg.2 (ra i.le_succ))
      have e : rat R n i - rat R n (aft P n i) = r i + (rat R n i - rat R n (i + 1)) := by
        simp only [r]; ring
      rw [e] at b1 ⊢
      linarith
    have b := Finset.sum_le_sum a
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub' (fun i => rat R n i)] at b
    have c : (rat R n 0 - rat R n m) * (u ^ 2 / R 1 ^ 2 / n) ≤ R 0 * (u ^ 2 / R 1 ^ 2 / n) :=
      mul_le_mul_of_nonneg_right (by linarith [rat_le h.1 n 0, rp m]) (by positivity)
    linarith
  -- each index
  have s5 : (1 - θ) * (u ^ 2 / n * ∑ i ∈ Finset.range m,
      (1 / rat R n (bef P i)) ^ 2 * (rat R n (bef P i) - rat R n (aft P n i))) ≤
      u ^ 2 / n * ∑ i ∈ Finset.range m, (1 / rat R n i - 1 / rat R n (bef P i)) +
        (1 - θ) * ∑ i ∈ Finset.range m, (rat R n i - rat R n (aft P n i)) *
          (u ^ 2 / n * (1 / rat R n i) ^ 2) := by
    have w0 : 0 ≤ u ^ 2 / n := by positivity
    have a : u ^ 2 / n * ∑ i ∈ Finset.range m,
        (1 / rat R n (bef P i)) ^ 2 * (rat R n (bef P i) - rat R n (aft P n i)) ≤
        u ^ 2 / n * ∑ i ∈ Finset.range m, (1 / rat R n i - 1 / rat R n (bef P i)) +
          ∑ i ∈ Finset.range m, (rat R n i - rat R n (aft P n i)) *
            (u ^ 2 / n * (1 / rat R n i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := (Finset.mem_range.1 hi).trans_le hmn
      have b := mul_le_mul_of_nonneg_left (cell_term (rp (aft P n i))
        (ra ((Nat.le_succ i).trans (aftm i hi'))) (ra (bef_le P i))) w0
      linarith
    have b : 0 ≤ u ^ 2 / n * ∑ i ∈ Finset.range m, (1 / rat R n i - 1 / rat R n (bef P i)) :=
      mul_nonneg w0 (Finset.sum_nonneg fun i _ => sub_nonneg.2 (inv_rat h.1 h1 n (bef_le P i)))
    have c := mul_le_mul_of_nonneg_left a (sub_nonneg.2 hθ1)
    nlinarith
  have s6 := cell_loss hP0 hPn hm hmn (R := rat R n) (κ := fun i => 1 / rat R n i)
    (fun i => ra i.le_succ) hC
  have t0 : 0 ≤ 1 - θ := by linarith
  have w0 : 0 ≤ u ^ 2 / n := by positivity
  have s7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s6 w0) t0
  have s8 := mul_le_mul_of_nonneg_left (s4.trans (by linarith [s3'] :
    _ ≤ ∑ i ∈ Finset.range m, r i * (W.Gam T (i + 1) - W.Gam T i) + 4 * R 0 * ε)) t0
  have e0 : 0 ≤ θ * (4 * R 0 * ε + R 0 * (u ^ 2 / R 1 ^ 2 / n)) := by positivity
  have s9 : (1 - θ) * (u ^ 2 / n * ∑ i ∈ Finset.range m,
      (1 / rat R n (bef P i)) ^ 2 * (rat R n (bef P i) - rat R n (aft P n i))) ≤
      cells u R P n (W.Gam S) + ρ / θ * (4 * μ.real {ω | S ω ≠ T ω}) + 4 * R 0 * ε +
        R 0 * (u ^ 2 / R 1 ^ 2 / n) := by
    nlinarith
  refine s7.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left s9 (Nat.cast_nonneg C)))
  ring

end walk

end GaussianRounds
