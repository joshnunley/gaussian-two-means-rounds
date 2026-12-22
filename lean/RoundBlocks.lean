import Mathlib

/-! Grids for the exact cost of `m` rounds. Within one block of time the step lengths are equal except
for a taper at both ends. The number of steps in each block is chosen from the increase of the price. -/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace GaussianRounds

/-- An increasing grid with `n` steps from `x` to `y`. -/
structure Steps (t : ℕ → ℝ) (n : ℕ) (x y : ℝ) : Prop where
  start : t 0 = x
  stop : t n = y
  inc : ∀ j < n, t j < t (j + 1)

/-- Integral of the price over one step. -/
def cell (k : ℝ → ℝ) (t : ℕ → ℝ) (j : ℕ) : ℝ := ∫ x in t j..t (j + 1), k x

/-- Loss of the delayed schedule on a grid, for the price `k`. -/
def miss (k : ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, cell k t j -
  ∑ j ∈ Finset.range (n - 1), cell k t j * √((t (j + 2) - t (j + 1)) / (t (j + 1) - t j))

variable {k : ℝ → ℝ} {t a b : ℕ → ℝ} {n m : ℕ} {x y z K : ℝ}

lemma Steps.mono (h : Steps t n x y) : ∀ i j, i ≤ j → j ≤ n → t i ≤ t j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j hij ih => exact fun hj => (ih (by omega)).trans (h.inc j hj).le

lemma Steps.mem (h : Steps t n x y) {j : ℕ} (hj : j ≤ n) : t j ∈ Icc x y :=
  ⟨h.start ▸ h.mono 0 j (Nat.zero_le _) hj, h.stop ▸ h.mono j n hj le_rfl⟩

lemma miss_congr (h : ∀ j ≤ n, a j = b j) : miss k a n = miss k b n := by
  unfold miss
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [cell, cell, h j (by omega), h (j + 1) (by omega)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [cell, cell, h j (by omega), h (j + 1) (by omega), h (j + 2) (by omega)]

/-- Splitting a grid can only increase the bound. -/
lemma miss_split (hc : ∀ j < n + m, 0 ≤ cell k t j) (hn : 0 < n) (hm : 0 < m) :
    miss k t (n + m) ≤ miss k t n + miss k (fun j => t (n + j)) m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold miss
  rw [Finset.sum_range_add, show n.succ + m.succ - 1 = n.succ + m by omega, Finset.sum_range_add,
    show n.succ - 1 = n by omega, show m.succ - 1 = m by omega, Finset.sum_range_succ (fun j =>
      cell k t j * √((t (j + 2) - t (j + 1)) / (t (j + 1) - t j))) n]
  have a := mul_nonneg (hc n (by omega)) (Real.sqrt_nonneg ((t (n + 2) - t (n + 1)) / (t (n + 1) - t n)))
  simp only [cell] at a ⊢
  simp only [← add_assoc] at a ⊢
  linarith

/-- Two grids in a row. -/
theorem steps_glue (hk : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ k x) (hx : 0 ≤ x) (hz : z ≤ 1)
    (ha : Steps a n x y) (hb : Steps b m y z) :
    ∃ t, Steps t (n + m) x z ∧ miss k t (n + m) ≤ miss k a n + miss k b m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨b, ?_, ?_⟩
    · rw [zero_add]; exact ⟨hb.start.trans (ha.stop.symm.trans ha.start), hb.stop, hb.inc⟩
    · simp [miss]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨a, ⟨ha.start, ha.stop.trans (hb.start.symm.trans hb.stop), ha.inc⟩, by simp [miss]⟩
  set t : ℕ → ℝ := fun j => if j ≤ n then a j else b (j - n) with ht
  have t1 : ∀ j ≤ n, t j = a j := fun j hj => if_pos hj
  have t2 : ∀ j, t (n + j) = b j := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [add_zero, t1 n le_rfl, ha.stop, hb.start]
    · simp only [t]; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have st : Steps t (n + m) x z := by
    refine ⟨(t1 0 (Nat.zero_le _)).trans ha.start, (t2 m).trans hb.stop, fun j hj => ?_⟩
    by_cases h : j < n
    · rw [t1 j h.le, t1 (j + 1) h]; exact ha.inc j h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [add_assoc, t2, t2]; exact hb.inc i (by omega)
  refine ⟨t, st, ?_⟩
  have c : ∀ j < n + m, 0 ≤ cell k t j := fun j hj => by
    refine intervalIntegral.integral_nonneg (st.inc j hj).le fun s hs => hk s ?_
    exact ⟨hx.trans ((st.mem hj.le).1.trans hs.1), (hs.2.trans (st.mem (Nat.succ_le_of_lt hj)).2).trans hz⟩
  refine (miss_split c hn hm).trans (le_of_eq ?_)
  rw [miss_congr t1, miss_congr (k := k) (a := fun j => t (n + j)) (b := b) fun j _ => t2 j]

/-- Weights equal to one except near both ends. -/
lemma exists_taper {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hn : 0 < n) : ∃ p : ℕ → ℝ,
    (∀ j < n, 0 < p j ∧ p j ≤ 1) ∧ p n = 0 ∧ p 0 ≤ 2 / θ / n ∧
      (∀ j < n, |p j - p (j + 1)| ≤ 2 / θ / n) ∧ (1 - θ) * n ≤ ∑ j ∈ Finset.range n, p j ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set L := 2 / θ / n with hL
  have L0 : 0 < L := by positivity
  set p : ℕ → ℝ := fun j => min 1 (min (L * (j + 1)) (L * (n - j))) with hp
  refine ⟨p, fun j hj => ⟨?_, min_le_left _ _⟩, ?_, ?_, fun j _ => ?_, ?_⟩
  · have : (j : ℝ) < n := by exact_mod_cast hj
    exact lt_min one_pos (lt_min (by positivity) (mul_pos L0 (by linarith)))
  · have a : 0 ≤ L * ((n : ℝ) + 1) := by positivity
    simp only [p, sub_self, mul_zero]
    rw [min_eq_right a, min_eq_right zero_le_one]
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans (le_of_eq ?_))
    push_cast; ring
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using L0.le) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (le_of_eq ?_) (le_of_eq ?_))
    · rw [show L * ((j : ℝ) + 1) - L * (((j + 1 : ℕ) : ℝ) + 1) = -L by push_cast; ring, abs_neg,
        abs_of_pos L0]
    · rw [show L * ((n : ℝ) - j) - L * ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) = L by push_cast; ring,
        abs_of_pos L0]
  · obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈(n : ℝ) * θ / 2⌉₊ := ⟨_, rfl⟩
    have c1 : (n : ℝ) * θ / 2 ≤ c := hc ▸ Nat.le_ceil _
    have c2 : (c : ℝ) < n * θ / 2 + 1 := hc ▸ Nat.ceil_lt_add_one (by positivity)
    have cp : 0 < c := by
      have : (0 : ℝ) < c := lt_of_lt_of_le (by positivity) c1
      exact_mod_cast this
    have big : ∀ r : ℝ, (c : ℝ) ≤ r → 1 ≤ L * r := fun r hr => by
      have : L * (n * θ / 2) = 1 := by rw [hL]; field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_left (c1.trans hr) L0.le
    have pt : ∀ j ∈ Finset.range n, 1 - ((if j < c - 1 then 1 else 0 : ℝ) + if n - j < c then 1 else 0) ≤
        p j ^ 2 := fun j hj => by
      have hj := Finset.mem_range.1 hj
      by_cases h1 : j < c - 1
      · rw [if_pos h1]
        split_ifs <;> nlinarith [sq_nonneg (p j)]
      by_cases h2 : n - j < c
      · rw [if_neg h1, if_pos h2]; nlinarith [sq_nonneg (p j)]
      rw [if_neg h1, if_neg h2]
      have a1 : (c : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : c ≤ j + 1)
      have a2 : (c : ℝ) ≤ (n : ℝ) - j := by
        rw [← Nat.cast_sub hj.le]; exact_mod_cast (by omega : c ≤ n - j)
      have : p j = 1 := min_eq_left (le_min (big _ a1) (big _ a2))
      rw [this]; norm_num
    refine le_trans ?_ (Finset.sum_le_sum pt)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Finset.sum_boole, Finset.sum_boole]
    have b1 : ((Finset.range n).filter fun j => j < c - 1).card ≤ c - 1 := by
      refine (Finset.card_le_card (t := Finset.range (c - 1)) fun j hj => ?_).trans
        (Finset.card_range _).le
      exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    have b2 : ((Finset.range n).filter fun j => n - j < c).card ≤ c - 1 := by
      refine (Finset.card_le_card (t := Finset.Ico (n - (c - 1)) n) fun j hj => ?_).trans ?_
      · have h := Finset.mem_filter.1 hj
        have := Finset.mem_range.1 h.1
        rw [Finset.mem_Ico]; omega
      · rw [Nat.card_Ico]; omega
    have b1' : (((Finset.range n).filter fun j => j < c - 1).card : ℝ) ≤ c - 1 := by
      rw [← Nat.cast_pred cp]; exact_mod_cast b1
    have b2' : (((Finset.range n).filter fun j => n - j < c).card : ℝ) ≤ c - 1 := by
      rw [← Nat.cast_pred cp]; exact_mod_cast b2
    linarith

/-- Summation by parts for increasing prices. -/
lemma abel_up {κ q : ℕ → ℝ} (hκ : ∀ j < n, κ j ≤ κ (j + 1)) (hq : ∀ j ≤ n, q j ≤ 1) :
    ∑ j ∈ Finset.range (n + 1), κ j * (q j - q (j + 1)) ≤
      κ 0 * q 0 + (κ n - κ 0) - κ n * q (n + 1) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have a := ih (fun j hj => hκ j (by omega)) fun j hj => hq j (by omega)
    have b := mul_nonneg (sub_nonneg.2 (hκ n (by omega))) (sub_nonneg.2 (hq (n + 1) le_rfl))
    nlinarith

/-- **Loss within one block.** The leading part is half the length of the block times the increase of
the price, divided by the number of steps. -/
theorem block_loss (hk : MonotoneOn k (Icc 0 1)) (h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ k x)
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, k x ≤ K) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hn : 0 < n)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ t, Steps t n x y ∧ miss k t n ≤
      (y - x) * (k y - k x) / (2 * (1 - θ)) / n + (4 / θ ^ 2 * K) / (1 - θ) / n ^ 2 := by
  obtain ⟨p, p1, pn, p0, pd, ps⟩ := exists_taper hθ hθ1 hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have xm : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxy.le.trans hy⟩
  have ym : y ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hxy.le, hy⟩
  have K0 : 0 ≤ K := (h0 x xm).trans (hK x xm)
  have T0 : 0 < 1 - θ := by linarith
  set P := ∑ j ∈ Finset.range n, p j ^ 2 with hP
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) ps
  set D := y - x
  have D0 : 0 < D := sub_pos.2 hxy
  have D1 : D ≤ 1 := by simp only [D]; linarith
  set t : ℕ → ℝ := fun j => x + D / P * ∑ i ∈ Finset.range j, p i ^ 2 with ht
  have dt : ∀ j, t (j + 1) - t j = D / P * p j ^ 2 := fun j => by
    simp only [t]; rw [Finset.sum_range_succ]; ring
  have st : Steps t n x y := by
    refine ⟨by simp [t], ?_, fun j hj => ?_⟩
    · simp only [t]; rw [← hP, div_mul_cancel₀ _ P0.ne']; simp only [D]; ring
    · have := (p1 j hj).1
      exact sub_pos.1 (by rw [dt]; positivity)
  refine ⟨t, st, ?_⟩
  have tm : ∀ j ≤ n, t j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨hx.trans (st.mem hj).1, (st.mem hj).2.trans hy⟩
  -- average prices
  set κ : ℕ → ℝ := fun j => cell k t j / (t (j + 1) - t j) with hκ
  have av : ∀ j < n, cell k t j = D / P * (κ j * p j ^ 2) ∧ k (t j) ≤ κ j ∧ κ j ≤ k (t (j + 1)) := by
    intro j hj
    have l := sub_pos.2 (st.inc j hj)
    have mj := tm j hj.le
    have mj' := tm (j + 1) hj
    have sub : Icc (t j) (t (j + 1)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc mj.1 mj'.2
    have i : IntervalIntegrable k volume (t j) (t (j + 1)) :=
      MonotoneOn.intervalIntegrable (by rw [uIcc_of_le (st.inc j hj).le]; exact hk.mono sub)
    have c1 : k (t j) * (t (j + 1) - t j) ≤ cell k t j := by
      have := intervalIntegral.integral_mono_on (st.inc j hj).le (by simp) i
        (f := fun _ => k (t j)) fun s hs => hk mj (sub hs) hs.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      unfold cell; linarith
    have c2 : cell k t j ≤ k (t (j + 1)) * (t (j + 1) - t j) := by
      have := intervalIntegral.integral_mono_on (st.inc j hj).le i (by simp)
        (g := fun _ => k (t (j + 1))) fun s hs => hk (sub hs) mj' hs.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      unfold cell; linarith
    refine ⟨?_, (le_div_iff₀ l).2 c1, (div_le_iff₀ l).2 c2⟩
    simp only [κ]
    have pj := (p1 j hj).1
    rw [dt]; field_simp
  -- the loss in terms of the weights
  have e : miss k t n = D / P * ∑ j ∈ Finset.range n, κ j * (p j * (p j - p (j + 1))) := by
    have e1 : ∑ j ∈ Finset.range (n - 1), cell k t j *
        √((t (j + 2) - t (j + 1)) / (t (j + 1) - t j)) =
          ∑ j ∈ Finset.range n, D / P * (κ j * (p j * p (j + 1))) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Finset.sum_range_succ, show p (m + 1) = 0 from pn, mul_zero, mul_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have jm : j < m := Finset.mem_range.1 hj
      have q0 := (p1 j (by omega)).1
      have q1 := (p1 (j + 1) (by omega)).1
      have r : (t (j + 2) - t (j + 1)) / (t (j + 1) - t j) = (p (j + 1) / p j) ^ 2 := by
        rw [dt j, dt (j + 1)]; field_simp
      rw [r, Real.sqrt_sq (by positivity), (av j (by omega)).1]
      field_simp
    unfold miss
    rw [e1, Finset.sum_congr rfl fun j hj => (av j (Finset.mem_range.1 hj)).1, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have κK : ∀ j < n, 0 ≤ κ j ∧ κ j ≤ K := fun j hj =>
    ⟨(h0 _ (tm j hj.le)).trans (av j hj).2.1, (av j hj).2.2.trans (hK _ (tm (j + 1) hj))⟩
  set L := 2 / θ / (n : ℝ) with hL
  have L0 : 0 < L := by positivity
  have s2 : ∑ j ∈ Finset.range n, κ j * (p j - p (j + 1)) ^ 2 ≤ n * (K * L ^ 2) := by
    refine (Finset.sum_le_card_nsmul _ _ (K * L ^ 2) fun j hj => ?_).trans (by simp)
    have hj := Finset.mem_range.1 hj
    refine mul_le_mul (κK j hj).2 ?_ (sq_nonneg _) K0
    rw [← sq_abs]; gcongr; exact pd j hj
  have s1 : ∑ j ∈ Finset.range n, κ j * (p j ^ 2 - p (j + 1) ^ 2) ≤ K * L ^ 2 + (k y - k x) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have a := abel_up (n := m) (κ := κ) (q := fun j => p j ^ 2)
      (fun j hj => (av j (by omega)).2.2.trans (av (j + 1) (by omega)).2.1) fun j hj => by
        have := p1 j (by omega); nlinarith
    refine a.trans ?_
    have b1 : p (m + 1) = 0 := pn
    have b2 := (av 0 (by omega)).2.1
    have b3 := (av m (by omega)).2.2
    rw [st.start] at b2
    rw [show t (m + 1) = y from st.stop] at b3
    have b4 : κ 0 * p 0 ^ 2 ≤ K * L ^ 2 := by
      have := (p1 0 (by omega)).1
      exact mul_le_mul (κK 0 (by omega)).2 (by gcongr) (sq_nonneg _) K0
    simp only [b1]
    nlinarith
  have s3 : ∑ j ∈ Finset.range n, κ j * (p j * (p j - p (j + 1))) ≤
      (k y - k x) / 2 + (n + 1) / 2 * (K * L ^ 2) := by
    have : ∑ j ∈ Finset.range n, κ j * (p j * (p j - p (j + 1))) =
        (∑ j ∈ Finset.range n, κ j * (p j ^ 2 - p (j + 1) ^ 2) +
          ∑ j ∈ Finset.range n, κ j * (p j - p (j + 1)) ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; linarith
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have E0 : 0 ≤ k y - k x := sub_nonneg.2 (hk xm ym hxy.le)
  have s4 : (n + 1) / 2 * (K * L ^ 2) ≤ 4 / θ ^ 2 * K / n := by
    have : 4 / θ ^ 2 * K / n = n * (K * L ^ 2) := by rw [hL]; field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [e]
  calc _ ≤ D / P * ((k y - k x) / 2 + 4 / θ ^ 2 * K / n) :=
        mul_le_mul_of_nonneg_left (s3.trans (by linarith)) (by positivity)
    _ ≤ D / ((1 - θ) * n) * ((k y - k x) / 2 + 4 / θ ^ 2 * K / n) := by gcongr
    _ = D * (k y - k x) / (2 * (1 - θ)) / n + D * ((4 / θ ^ 2 * K) / (1 - θ) / n ^ 2) := by
        field_simp
    _ ≤ _ := by
        have : 0 ≤ (4 / θ ^ 2 * K) / (1 - θ) / n ^ 2 := by positivity
        gcongr
        exact mul_le_of_le_one_left this D1

end GaussianRounds
