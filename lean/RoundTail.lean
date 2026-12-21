import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

/-- Indices start at zero. g is the slack in the upper bound for the tail at i. -/
theorem tailSummation (n : ℕ) (k g : ℕ → ℝ)
    (hk : Monotone k) (hg : ∀ i ≤ n, 0 ≤ g i) :
    k 0*g 0 - k n*g n ≤ ∑ i ∈ range n, k i*(g i - g (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hint := ih (fun i hi => hg i (Nat.le_succ_of_le hi))
    have h := mul_le_mul_of_nonneg_right (hk (Nat.le_succ n)) (hg (n+1) le_rfl)
    linarith

theorem weightedTails (n : ℕ) (k p P Q : ℕ → ℝ)
    (hk : Monotone k) (hp : ∀ i < n, P i-P (i+1)=p i)
    (hq : ∀ i ≤ n, P i ≤ Q i) (hz : Q n = P n) :
    (∑ i ∈ range n, k i*p i)+k 0*(Q 0-P 0) ≤ ∑ i ∈ range n, k i*(Q i-Q (i+1)) := by
  have h := tailSummation n k (fun i => Q i-P i) hk (fun i h => sub_nonneg.mpr (hq i h))
  rw [add_comm, ← le_sub_iff_add_le, ← sum_sub_distrib]
  simp only [hz, sub_self, mul_zero, sub_zero] at h
  refine h.trans (le_of_eq (sum_congr rfl ?_))
  intro i hi
  rw [← hp i (mem_range.mp hi)]
  ring

theorem strengthenedGrid (n : ℕ) (k p P t : ℕ → ℝ) (u : ℝ)
    (hk : Monotone k) (hk₀ : 0 ≤ k 0)
    (hp : ∀ i < n, P i-P (i+1)=p i) (hend : P n=0) (ht : t n=1)
    (hq : ∀ i ≤ n, P i ≤ u^2*(1-t i)) (h0 : t 0=0)
    (hd : P 0 ≤ u^2*(1-t 1)) :
    (∑ i ∈ range n, k i*p i) + k 0*u^2*t 1 ≤
      u^2 * ∑ i ∈ range n, k i*(t (i+1)-t i) := by
  have h := weightedTails n k p P (fun i => u^2*(1-t i)) hk hp hq (by simp [ht,hend])
  have hs : k 0*u^2*t 1 ≤ k 0*(u^2*(1-t 0)-P 0) := by
    rw [h0]
    linarith only [mul_le_mul_of_nonneg_left hd hk₀]
  refine (add_le_add le_rfl hs).trans (h.trans (le_of_eq ?_))
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem finalKnown {p u t : ℝ} (ht : t=1) (hp : 0 ≤ p) (h : p ≤ u^2*(1-t)) :
    p=0 := by
  simp only [ht, sub_self, mul_zero] at h
  exact le_antisymm h hp

end GaussianRounds

#print axioms GaussianRounds.tailSummation
#print axioms GaussianRounds.weightedTails
#print axioms GaussianRounds.strengthenedGrid
#print axioms GaussianRounds.finalKnown
