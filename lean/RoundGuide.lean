import RoundEuler

/-! A guided feedback on a fine grid nearly attains the recursion. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {β : ℝ → ℝ}

lemma Guided.mono {K M : ℕ} {η η' : ℝ} {p : ℕ → ℝ → ℝ} (h : Guided β K M η p) (hη : η ≤ η') :
    Guided β K M η' p := by
  obtain ⟨m, hm, g⟩ := h
  exact ⟨m, hm.trans (add_le_add (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)) le_rfl), g⟩

/-- **Guided feedbacks are nearly optimal.** -/
theorem guide_reach (h : Cone β) {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ M ≥ M0, 0 < M → ∃ p : ℕ → ℝ → ℝ, (∀ k, Monotone (p k)) ∧ (∀ k x, |p k x| ≤ 1) ∧
      Guided β K M ε p ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ (K * M) (mesh (K * M))),
        run (slope β K) (mesh K) (fun x => |x|) 0 K 0 ≤
          W.reward (fun j => slope β K (j / M)) (fun x => |x|) 0
            (fun k ω => p k (W.feed (fun j => slope β K (j / M)) p k ω)) + ε := by
  set l := slope β K with hld
  have hl : ∀ k, 0 ≤ l k := slope_nonneg h K
  set L := ∑ i ∈ Finset.range K, l i with hLd
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => hl i
  have hR := room_nonneg L
  obtain ⟨η, hη, hηε, M0, hM0⟩ := small_sum hK (Q := fun η => toll L (L + 1 / √η)) (fun η _ => by
    unfold toll; positivity) (mul_nonneg hL0 hR) hε
  refine ⟨M0, fun M hM hM1 => ?_⟩
  obtain ⟨m, hm2, hm1, hm3, hs⟩ := hM0 M hM hM1
  have base := run_chord h hM1 (K := K)
  have hN1 : 0 < K * M := Nat.mul_pos hK hM1
  have dl : ∀ j < K * M, l (j / M) ≤ L := fun j hj =>
    Finset.single_le_sum (f := l) (fun i _ => hl i)
      (Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)))
  have hNr : (0 : ℝ) < (K * M : ℕ) := by exact_mod_cast hN1
  set p : ℕ → ℝ → ℝ := fun k => if k + m < K * M then heat (mesh (K * M) k) (swell β K M (k + 1))
    else fun _ => 0 with hp
  have hpm : ∀ k, Monotone (p k) := fun k => by
    rw [hp]; simp only
    split_ifs
    · intro x y hxy
      have mi := (run_nice (fun i => hl (i / M)) (mesh_ne hN1) nice_abs (K * M - (k + 1)) (k + 1)).mild
      exact integral_mono (mi.int_shift _ x) (mi.int_shift _ y)
        fun z => swell_mono h hN1 (k + 1) (by linarith)
    · exact monotone_const
  have hpb : ∀ k x, |p k x| ≤ 1 := fun k x => by
    rw [hp]; simp only
    split_ifs
    · exact heat_unit' (run_nice (fun i => hl (i / M)) (mesh_ne hN1) nice_abs (K * M - (k + 1))
        (k + 1)).mild (swell_abs h hN1 (k + 1)) x
    · simp
  refine ⟨p, hpm, hpb, ⟨m, hm3.trans (add_le_add (mul_le_mul_of_nonneg_right hηε hNr.le) le_rfl),
    fun k hk => by rw [hp]; simp only [hk, if_true]⟩, fun {Ω} _ {μ} _ W => ?_⟩
  have key := Walk.reward_ge (W := W) (l := fun j => l (j / M)) (p := p) (fun k => hl _)
    (fun k => (hpm k).measurable) hpb
    (e := fun k => if k + m < K * M then
      toll L (L + 1 / √η) * (1 / (K * M : ℕ) * √(1 / (K * M : ℕ))) else
        L * room L * (1 / (K * M : ℕ))) fun k n hkn x => by
      have hd0 := mesh_ne hN1 k
      have hd1 : mesh (K * M) k ≤ 1 := by
        rw [← NNReal.coe_le_coe, mesh_coe, NNReal.coe_one, div_le_one hNr]; exact_mod_cast hN1
      have hln := dl k (by omega)
      have hn : K * M - (k + 1) = n := by omega
      by_cases hg : k + m < K * M
      · simp only [hp, hg, if_true]
        obtain ⟨c, hc, hcC⟩ := left_fine (l := fun j => l (j / M)) (d := mesh (K * M) k) (k := k + 1)
          (n := n - 1) (fun i => hl _) hd0 (L := L) (fun i _ hi => dl i (by omega)) (by omega) 0
        rw [show n - 1 + (0 + 1) = n by omega] at hc
        have hσ : swell β K M (k + 1) = pull (fun j => l (j / M)) (mesh (K * M)) (fun x => |x|) sgn
          (k + 1) n := by rw [swell, hn]
        rw [hσ]
        have hτ : η ≤ ((n - 1 : ℕ) : ℝ) * (mesh (K * M) k : ℝ≥0) := by
          have h1 : ((m - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          rw [mesh_coe, mul_one_div, le_div_iff₀ hNr]
          linarith
        have hc' : ∀ x, c x ≤ L + 1 / √η := fun x => (hcC x).trans (add_le_add le_rfl
          (one_div_le_one_div_of_le (Real.sqrt_pos.2 hη) (Real.sqrt_le_sqrt hτ)))
        have := feed_loss (hl (k / M)) hln hd1 hc hc' x
        rw [← mesh_coe (K * M) k]
        exact this
      · simp only [hp, hg, if_false]
        have := rest_loss (hl (k / M)) hln hd1
          (run_nice (fun j => hl (j / M)) (mesh_ne hN1) nice_abs n (k + 1)).lip x
        rw [← mesh_coe (K * M) k]
        simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero]
        exact this
  rw [base] at key
  exact key.trans (add_le_add le_rfl hs)

end GaussianRounds

#print axioms GaussianRounds.guide_reach
