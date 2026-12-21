import RoundLoss
import RoundTrim

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem gridCharge (n : ℕ) (k P t : ℕ → ℝ) (U : ℕ → E) (u : ℝ)
    (hk : Monotone k) (hk₀ : 0 ≤ k 0) (ht₁ : 0 ≤ t 1)
    (hp : ∀ i < n, P i-P (i+1)=‖U i‖^2) (hend : P n=0) (ht : t n=1)
    (hq : ∀ i ≤ n, P i ≤ u^2*(1-t i)) (h0 : t 0=0)
    (hd : P 0 ≤ u^2*(1-t 1)) (hz : U n=0) :
    charge (n+1) k U ≤ u^2*∑ i ∈ range n, k i*(t (i+1)-t i) := by
  have h := strengthenedGrid n k (fun i => ‖U i‖^2) P t u hk hk₀ hp hend ht hq h0 hd
  unfold charge
  rw [sum_range_succ, hz, norm_zero]
  have hn : 0 ≤ k 0*u^2*t 1 := by positivity
  linarith

theorem converseGrid (n : ℕ) (U T : ℕ → E) (k R P t : ℕ → ℝ)
    (A u B I W Z e : ℝ)
    (hk : Monotone k) (hk₀ : 0 ≤ k 0) (ht₁ : 0 ≤ t 1)
    (hp : ∀ i < n, P i-P (i+1)=‖U i‖^2) (hend : P n=0) (ht : t n=1)
    (hq : ∀ i ≤ n, P i ≤ u^2*(1-t i)) (h0 : t 0=0)
    (hd : P 0 ≤ u^2*(1-t 1)) (hz : U n=0)
    (hr : ∀ i, k i*R i=1) (hw : charge (n+1) R T + e = W)
    (ha : 2*B + u^2*I + W + 2*Z ≤ 2*A) :
    u^2*(I-∑ i ∈ range n, k i*(t (i+1)-t i))+e+2*Z ≤
      2*(A-(B+ ∑ i ∈ range (n+1), inner ℝ (U i) (T i))) :=
  twoLosses n U T k R A u B I _ W Z e hk hk₀ hr
    (gridCharge n k P t U u hk hk₀ ht₁ hp hend ht hq h0 hd hz) hw ha

theorem coarseCoefficient (I : Finset ℕ) (d k : ℕ → ℝ) (m : ℕ)
    (u A S X Y e : ℝ) (hc : I.card ≤ m+1) (hk : ∀ i ∈ I, 0 ≤ k i)
    (h : X+Y ≤ 2*(A-S))
    (hx : u^2/2*(∑ i ∈ I, k i*(d i)^2)-e ≤ X)
    (hy : u^2/2*(∑ i ∈ I, k i*(d i)^2)-e ≤ Y) :
    u^2/2*(∑ i ∈ I, √(k i)*d i)^2 ≤ ((m:ℝ)+1)*(A-S+e) := by
  have ht := twoHalves h hx hy
  have hh := mul_le_mul_of_nonneg_left (keptSquares I d k m hc hk)
    (show 0 ≤ u^2/2 by positivity)
  linarith only [hh, mul_le_mul_of_nonneg_left ht (show 0 ≤ (m:ℝ)+1 by positivity)]

end GaussianRounds

#print axioms GaussianRounds.gridCharge
#print axioms GaussianRounds.converseGrid
#print axioms GaussianRounds.coarseCoefficient
