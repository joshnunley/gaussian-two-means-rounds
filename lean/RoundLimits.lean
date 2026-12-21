import RoundBase

open Real Finset MeasureTheory
noncomputable section
namespace GaussianRounds

open Filter Topology

theorem lengthRatio : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h
  exact h.congr (fun n => by field_simp; ring)

theorem oneMore {f : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*f n) atTop (𝓝 C))
    (hz : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n) atTop (𝓝 C) := by
  have hs := h.add hz
  rw [add_zero] at hs
  exact hs.congr (fun n => by ring)

theorem gainLimit {H : ℕ → ℝ} {A C u : ℝ}
    (h : Tendsto H atTop (𝓝 A))
    (hd : Tendsto (fun n : ℕ => (n:ℝ)*(A-H n)) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (n:ℝ)*(u^2+A^2-(u^2+(H n)^2))) atTop (𝓝 (2*A*C)) := by
  have ht := hd.mul ((tendsto_const_nhds (x := A)).add h)
  rw [show C*(A+A)=2*A*C by ring] at ht
  exact ht.congr (fun n => by ring)

theorem explicitCenters {G Q : ℕ → ℝ} {V C : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*(V-G n)) atTop (𝓝 C))
    (hz : Tendsto G atTop (𝓝 V))
    (hn : ∀ n, G n ≤ Q (n+1)) (hu : ∀ n, Q (n+1) ≤ G (n+1)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*(V-Q (n+1))) atTop (𝓝 C) := by
  have h0 : Tendsto (fun n => V-G n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := V)).sub hz
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(V-G (n+1))) atTop (𝓝 C) := by
    simpa [Function.comp_def] using h.comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 (oneMore h h0)
    (fun n => mul_le_mul_of_nonneg_left (sub_le_sub_left (hu n) _) (by positivity))
    (fun n => mul_le_mul_of_nonneg_left (sub_le_sub_left (hn n) _) (by positivity))

end GaussianRounds

#print axioms GaussianRounds.lengthRatio
#print axioms GaussianRounds.oneMore
#print axioms GaussianRounds.gainLimit
#print axioms GaussianRounds.explicitCenters
