import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Cells of a finite set of cut times on a grid. A price that is constant on cells pays for delayed
predictions, and the loss of such prices is bounded below through the number of cells. -/

open Finset

namespace GaussianRounds

/-- Last cut at or before `i`. -/
def bef (P : Finset ℕ) (i : ℕ) : ℕ := Nat.findGreatest (· ∈ P) i

/-- First cut after `i`, and `n` from time `n` on. -/
noncomputable def aft (P : Finset ℕ) (n i : ℕ) : ℕ := if i < n then sInf {p | p ∈ P ∧ i < p} else n

variable {P P' : Finset ℕ} {n i p : ℕ}

lemma bef_le (P : Finset ℕ) (i : ℕ) : bef P i ≤ i := Nat.findGreatest_le i

lemma bef_mem (h0 : 0 ∈ P) (i : ℕ) : bef P i ∈ P :=
  Nat.findGreatest_spec (P := (· ∈ P)) (Nat.zero_le i) h0

lemma le_bef (hp : p ∈ P) (h : p ≤ i) : p ≤ bef P i := Nat.le_findGreatest h hp

lemma bef_self (hp : p ∈ P) : bef P p = p := (bef_le P p).antisymm (le_bef hp le_rfl)

lemma aft_end (P : Finset ℕ) (n : ℕ) : aft P n n = n := by simp [aft]

lemma aft_spec (hn : n ∈ P) (hi : i < n) : aft P n i ∈ P ∧ i < aft P n i := by
  rw [aft, if_pos hi]
  exact Nat.sInf_mem (s := {p | p ∈ P ∧ i < p}) ⟨n, hn, hi⟩

lemma aft_le (hi : i < n) (hp : p ∈ P) (h : i < p) : aft P n i ≤ p := by
  rw [aft, if_pos hi]
  exact Nat.sInf_le (s := {p | p ∈ P ∧ i < p}) ⟨hp, h⟩

lemma aft_le_end (hn : n ∈ P) (i : ℕ) : aft P n i ≤ n := by
  by_cases hi : i < n
  · exact aft_le hi hn hi
  · simp [aft, hi]

lemma aft_mem (hn : n ∈ P) (i : ℕ) : aft P n i ∈ P := by
  by_cases hi : i < n
  · exact (aft_spec hn hi).1
  · simpa [aft, hi] using hn

lemma aft_mono (hn : n ∈ P) (i : ℕ) : aft P n i ≤ aft P n (i + 1) := by
  by_cases h : i + 1 < n
  · have a := aft_spec hn h
    exact aft_le (by omega) a.1 (by omega)
  · have : aft P n (i + 1) = n := by simp [aft, h]
    rw [this]; exact aft_le_end hn i

/-- The next cut changes only at cuts. -/
lemma aft_same (hn : n ∈ P) (hi : i < n) (h : i + 1 ∉ P) : aft P n (i + 1) = aft P n i := by
  refine le_antisymm ?_ (aft_mono hn i)
  have a := aft_spec hn hi
  have b : aft P n i ≠ i + 1 := fun e => h (e ▸ a.1)
  by_cases h' : i + 1 < n
  · exact aft_le h' a.1 (by omega)
  · have : i + 1 = n := by omega
    exact absurd (this ▸ hn) h

lemma bef_refine (h : P ⊆ P') (h0 : 0 ∈ P) (i : ℕ) : bef P i ≤ bef P' i :=
  le_bef (h (bef_mem h0 i)) (bef_le P i)

lemma aft_refine (h : P ⊆ P') (hn : n ∈ P) (i : ℕ) : aft P' n i ≤ aft P n i := by
  by_cases hi : i < n
  · have a := aft_spec hn hi
    exact aft_le hi (h a.1) a.2
  · simp [aft, hi]

lemma bef_aft {l : ℕ} (hn : n ∈ P) (h : aft P n i ≤ l) : aft P n i ≤ bef P l := le_bef (aft_mem hn i) h

/-- **Budget of a price that is constant on cells.** -/
lemma cell_budget (hn : n ∈ P) {κ : ℕ → ℝ} (hκ : ∀ i j, i ≤ j → κ i ≤ κ j) :
    κ 0 * aft P n 0 + ∑ i ∈ range n, κ (aft P n i) * ((aft P n (i + 1) : ℝ) - aft P n i) ≤
      ∑ l ∈ range n, κ (bef P l) := by
  have key : ∀ M, κ 0 * aft P n 0 +
      ∑ i ∈ range M, κ (aft P n i) * ((aft P n (i + 1) : ℝ) - aft P n i) ≤
        ∑ l ∈ range (aft P n M), κ (bef P l) := by
    intro M
    induction M with
    | zero =>
      rw [sum_range_zero, add_zero, mul_comm, ← nsmul_eq_mul]
      refine le_trans ?_ (card_nsmul_le_sum (range (aft P n 0)) (fun l => κ (bef P l)) (κ 0)
        fun l _ => hκ _ _ (Nat.zero_le _))
      rw [card_range]
    | succ M ih =>
      have m := aft_mono hn (P := P) (n := n) M
      rw [sum_range_succ, ← sum_range_add_sum_Ico _ m, ← add_assoc]
      refine add_le_add ih ?_
      rw [← Nat.cast_sub m, mul_comm, ← nsmul_eq_mul]
      refine le_trans ?_ (card_nsmul_le_sum (Ico (aft P n M) (aft P n (M + 1))) (fun l => κ (bef P l))
        (κ (aft P n M)) fun l hl => hκ _ _ (bef_aft hn (mem_Ico.1 hl).1))
      rw [Nat.card_Ico]
  have := key n
  rwa [aft_end] at this

/-- Cost of delayed predictions at a price that is constant on cells. The mean square errors are
bounded at the cuts only. -/
lemma cell_cost (h0 : 0 ∈ P) (hn : n ∈ P) (hP : ∀ p ∈ P, p ≤ n) {κ : ℕ → ℝ} (hκ0 : 0 ≤ κ 0)
    (hκ : ∀ i j, i ≤ j → κ i ≤ κ j) {e : ℕ → ℝ} {v w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hv : v ≤ w * n)
    (he : ∀ i ∈ P, i < n → e i ≤ w * (n - aft P n i) + δ) :
    κ 0 * v + (κ (aft P n 0) - κ 0) * e 0 +
      ∑ i ∈ range n, (κ (aft P n (i + 1)) - κ (aft P n i)) * e (i + 1) ≤
        w * ∑ l ∈ range n, κ (bef P l) + δ * κ n := by
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · have : aft P 0 0 = 0 := aft_end P 0
    simp only [this, sub_self, zero_mul, add_zero, range_zero, sum_empty, mul_zero, zero_add]
    simp only [Nat.cast_zero, mul_zero] at hv
    nlinarith [mul_nonneg hδ hκ0, mul_nonneg hκ0 (neg_nonneg.2 hv)]
  have st : ∀ i ∈ range n, (κ (aft P n (i + 1)) - κ (aft P n i)) * e (i + 1) ≤
      (κ (aft P n (i + 1)) - κ (aft P n i)) * (w * (n - aft P n (i + 1)) + δ) := fun i hi => by
    have hi := mem_range.1 hi
    by_cases h : i + 1 ∈ P
    · rcases (hP _ h).eq_or_lt with h1 | h1
      · have a : aft P n (i + 1) = n := by rw [h1, aft_end]
        have b : aft P n i = n := le_antisymm (aft_le_end hn i) (by have := (aft_spec hn hi).2; omega)
        rw [a, b, sub_self, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (he _ h h1) (sub_nonneg.2 (hκ _ _ (aft_mono hn i)))
    · rw [aft_same hn hi h, sub_self, zero_mul, zero_mul]
  have s0 : (κ (aft P n 0) - κ 0) * e 0 ≤ (κ (aft P n 0) - κ 0) * (w * (n - aft P n 0) + δ) :=
    mul_le_mul_of_nonneg_left (he 0 h0 n0) (sub_nonneg.2 (hκ _ _ (Nat.zero_le _)))
  have v0 := mul_le_mul_of_nonneg_left hv hκ0
  have ab : ∀ M, κ 0 * (w * n) + (κ (aft P n 0) - κ 0) * (w * (n - aft P n 0) + δ) +
      ∑ i ∈ range M, (κ (aft P n (i + 1)) - κ (aft P n i)) * (w * (n - aft P n (i + 1)) + δ) =
      w * (κ 0 * aft P n 0 + ∑ i ∈ range M, κ (aft P n i) * ((aft P n (i + 1) : ℝ) - aft P n i)) +
        κ (aft P n M) * (w * (n - aft P n M)) + δ * (κ (aft P n M) - κ 0) := by
    intro M
    induction M with
    | zero => simp; ring
    | succ M ih => rw [sum_range_succ, sum_range_succ]; linarith
  have c := ab n
  rw [aft_end, sub_self, mul_zero, mul_zero, add_zero] at c
  have b := cell_budget hn hκ
  have w0 := mul_le_mul_of_nonneg_left b hw
  have s1 := sum_le_sum st
  nlinarith [mul_nonneg hδ hκ0]

/-- A sum over the indices before a cut, cell by cell. -/
lemma sum_cells (h0 : 0 ∈ P) (hn : n ∈ P) {m : ℕ} (hm : m ∈ P) (hmn : m ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ range m, f i = ∑ a ∈ P.filter (· < m), ∑ i ∈ Ico a (aft P n a), f i := by
  rw [← sum_fiberwise_of_maps_to (s := range m) (t := P.filter (· < m)) (g := bef P)
    fun i hi => mem_filter.2 ⟨bef_mem h0 i, (bef_le P i).trans_lt (mem_range.1 hi)⟩]
  refine sum_congr rfl fun a ha => sum_congr ?_ fun _ _ => rfl
  obtain ⟨aP, am⟩ := mem_filter.1 ha
  have an : a < n := by omega
  ext i
  rw [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨him, rfl⟩
    refine ⟨bef_le P i, ?_⟩
    by_contra h
    have a1 := aft_spec hn an
    have a2 := le_bef a1.1 (not_lt.1 h)
    omega
  · rintro ⟨h1, h2⟩
    have h3 := aft_le an hm am
    refine ⟨by omega, le_antisymm ?_ (le_bef aP h1)⟩
    by_contra h
    have a1 := aft_le an (bef_mem h0 i) (not_le.1 h)
    have a2 := bef_le P i
    omega

/-- Within a cell the cuts are its ends. -/
lemma bef_cell (h0 : 0 ∈ P) {a : ℕ} (ha : a ∈ P) (an : a < n) (hi : i ∈ Ico a (aft P n a)) :
    bef P i = a := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 hi
  refine le_antisymm ?_ (le_bef ha h1)
  by_contra h
  have a1 := aft_le an (bef_mem h0 i) (not_le.1 h)
  have a2 := bef_le P i
  omega

lemma aft_cell (hn : n ∈ P) {a : ℕ} (an : a < n) (hi : i ∈ Ico a (aft P n a)) :
    aft P n i = aft P n a := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 hi
  have hi' : i < n := h2.trans_le (aft_le_end hn a)
  refine le_antisymm (aft_le hi' (aft_spec hn an).1 h2) ?_
  have a1 := aft_spec hn hi'
  exact aft_le an a1.1 (by omega)

/-- **Loss through the number of cells.** Each cell of length `ℓ`, height `h` of the reciprocal price
and price `k` at its start contributes `ℓ * h * k ^ 2`. -/
theorem cell_loss (h0 : 0 ∈ P) (hn : n ∈ P) {m : ℕ} (hm : m ∈ P) (hmn : m ≤ n) {R κ : ℕ → ℝ}
    (hR : ∀ i, R (i + 1) ≤ R i) {C : ℕ} (hC : (P.filter (· < m)).card ≤ C) :
    (∑ i ∈ range m, κ (bef P i) * √(R i - R (i + 1))) ^ 2 ≤
      C * ∑ i ∈ range m, κ (bef P i) ^ 2 * (R (bef P i) - R (aft P n i)) := by
  rw [sum_cells h0 hn hm hmn, sum_cells h0 hn hm hmn]
  have cell : ∀ a ∈ P.filter (· < m),
      (∑ i ∈ Ico a (aft P n a), κ (bef P i) * √(R i - R (i + 1))) ^ 2 ≤
        ∑ i ∈ Ico a (aft P n a), κ (bef P i) ^ 2 * (R (bef P i) - R (aft P n i)) := fun a ha => by
    obtain ⟨aP, am⟩ := mem_filter.1 ha
    have an : a < n := by omega
    have e1 : ∑ i ∈ Ico a (aft P n a), κ (bef P i) * √(R i - R (i + 1)) =
        κ a * ∑ i ∈ Ico a (aft P n a), √(R i - R (i + 1)) := by
      rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [bef_cell h0 aP an hi]
    have e2 : ∑ i ∈ Ico a (aft P n a), κ (bef P i) ^ 2 * (R (bef P i) - R (aft P n i)) =
        (Ico a (aft P n a)).card * (κ a ^ 2 * (R a - R (aft P n a))) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => by rw [bef_cell h0 aP an hi, aft_cell hn an hi]
    have e3 : ∑ i ∈ Ico a (aft P n a), √(R i - R (i + 1)) ^ 2 = R a - R (aft P n a) := by
      have t := sum_Ico_sub (fun i => -R i) (aft_spec hn an).2.le
      rw [show R a - R (aft P n a) = -R (aft P n a) - -R a by ring, ← t]
      exact sum_congr rfl fun i _ => by rw [Real.sq_sqrt (sub_nonneg.2 (hR i))]; ring
    have cs := sq_sum_le_card_mul_sum_sq (s := Ico a (aft P n a)) (f := fun i => √(R i - R (i + 1)))
    rw [e3] at cs
    rw [e1, e2, mul_pow]
    calc κ a ^ 2 * (∑ i ∈ Ico a (aft P n a), √(R i - R (i + 1))) ^ 2 ≤
          κ a ^ 2 * ((Ico a (aft P n a)).card * (R a - R (aft P n a))) :=
          mul_le_mul_of_nonneg_left cs (sq_nonneg _)
      _ = _ := by ring
  refine (sq_sum_le_card_mul_sum_sq (s := P.filter (· < m))).trans ?_
  have s := sum_le_sum cell
  have p : (0 : ℝ) ≤ ∑ a ∈ P.filter (· < m),
      (∑ i ∈ Ico a (aft P n a), κ (bef P i) * √(R i - R (i + 1))) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ (C : ℝ) * ∑ a ∈ P.filter (· < m),
        (∑ i ∈ Ico a (aft P n a), κ (bef P i) * √(R i - R (i + 1))) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hC) p
    _ ≤ _ := mul_le_mul_of_nonneg_left s (by positivity)

/-- One index of a cell. -/
lemma cell_term {a r b : ℝ} (hb : 0 < b) (h1 : b ≤ r) (h2 : r ≤ a) :
    (1 / a) ^ 2 * (a - b) ≤ 1 / r - 1 / a + (r - b) * (1 / r) ^ 2 := by
  have r0 : 0 < r := hb.trans_le h1
  have a0 : 0 < a := r0.trans_le h2
  have k : 1 / a ≤ 1 / r := one_div_le_one_div_of_le r0 h2
  have k0 : 0 < 1 / a := by positivity
  have e : 1 / r - 1 / a = (a - r) * (1 / r) * (1 / a) := by field_simp
  have e1 : (a - r) * (1 / a) ^ 2 ≤ (a - r) * (1 / r) * (1 / a) := by
    have := mul_le_mul_of_nonneg_left k (mul_nonneg (sub_nonneg.2 h2) k0.le)
    nlinarith
  have e2 : (r - b) * (1 / a) ^ 2 ≤ (r - b) * (1 / r) ^ 2 := by gcongr
  rw [e]; linarith

/-- Summation by parts against a uniformly small sequence. -/
lemma cells_small {r g : ℕ → ℝ} {ε : ℝ} {m : ℕ} (hg : ∀ i ≤ m, |g i| ≤ ε) :
    |∑ i ∈ range m, r i * (g (i + 1) - g i)| ≤
      ε * (|r m| + |r 0| + ∑ i ∈ range m, |r (i + 1) - r i|) := by
  have key : ∀ k ≤ m, |∑ i ∈ range k, r i * (g (i + 1) - g i) - (r k * g k - r 0 * g 0)| ≤
      ε * ∑ i ∈ range k, |r (i + 1) - r i| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have a := ih (by omega)
      have b : |(r (k + 1) - r k) * g (k + 1)| ≤ ε * |r (k + 1) - r k| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hg _ hk) (abs_nonneg _)
      rw [sum_range_succ, sum_range_succ, mul_add]
      refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add a b))
      congr 1; ring
  have a := key m le_rfl
  have b : |r m * g m - r 0 * g 0| ≤ ε * |r m| + ε * |r 0| := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hg _ le_rfl) (abs_nonneg _)
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hg _ (Nat.zero_le _)) (abs_nonneg _)
  have c := abs_add_le (∑ i ∈ range m, r i * (g (i + 1) - g i) - (r m * g m - r 0 * g 0))
    (r m * g m - r 0 * g 0)
  rw [sub_add_cancel] at c
  refine c.trans ((add_le_add a b).trans (le_of_eq ?_)); ring

end GaussianRounds
