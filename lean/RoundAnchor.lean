import RoundFinal
import RoundGain

/-! One nearly optimal sign on every fine grid serves as an anchor. Its mean square predictions follow
the optimal price at every grid time up to a fixed time before the end, and every nearly optimal sign
agrees with it outside an event of small probability. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {R : ℝ → ℝ} {u : ℝ}

lemma low_price (h : Rate R) (h1 : 0 < R 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    R 1 ≤ R t ∧ 0 < R t := by
  have a := h.toCone.anti ht (right_mem_Icc.2 zero_le_one) ht.2
  exact ⟨a, h1.trans_le a⟩

lemma pay_lip (h : Best u R) (h1 : 0 < R 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    pay u R t - pay u R s ≤ u ^ 2 / R 1 ^ 2 * (t - s) := by
  obtain ⟨e, i⟩ := pay_sub h ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩
  rw [e, mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hst i (by simp) fun r hr => ?_
  have := (low_price h.1 h1 ⟨hs.trans hr.1, hr.2.trans ht⟩).1
  gcongr

/-- **Anchor.** -/
theorem anchor (h : Best u R) (h1 : 0 < R 1)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∀ ε' > 0, ∀ s < 1, ∃ N₀ > 0, ∀ p > 0, ∀ n, n = N₀ * p →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ n (mesh n)), ∃ T, W.Sign T ∧ value R - W.score R T ≤ ε' ∧
          (∀ k ≤ n, (k : ℝ) / n ≤ s → |W.Gam T k - pay u R ((k : ℝ) / n)| ≤ ε') ∧
          ∀ S, W.Sign S → value R - W.score R S ≤ e → μ.real {ω | S ω ≠ T ω} ≤ ε := by
  have cone := h.1.toCone
  obtain ⟨e1, he1, ha⟩ := agree cone hε
  obtain ⟨K1, hK1⟩ := le_chord cone he1
  refine ⟨e1 / 2, by positivity, fun ε' hε' s hs => ?_⟩
  set K := max 2 K1
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by omega
  obtain ⟨M1, hM1⟩ := ha K hK2
  set L := u ^ 2 / R 1 ^ 2
  have L0 : 0 ≤ L := by positivity
  set δ := min (e1 / 2) (ε' / 2)
  have δ0 : 0 < δ := by positivity
  obtain ⟨i, hi⟩ : ∃ i : ℕ, 1 / (1 - s) + 2 * L / ε' < 2 ^ i := by
    obtain ⟨i, hi⟩ := exists_nat_gt (1 / (1 - s) + 2 * L / ε')
    exact ⟨i, hi.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  have s1 : 0 < 1 - s := by linarith
  have J0 : (0 : ℝ) < 2 ^ i := by positivity
  have i1 : 1 / 2 ^ i < 1 - s := by
    rw [div_lt_comm₀ J0 s1]
    have : 0 ≤ 2 * L / ε' := by positivity
    linarith
  have i2 : L * (1 / 2 ^ i) ≤ ε' / 2 := by
    have : 0 < 1 / (1 - s) := by positivity
    have a : 2 * L / ε' < 2 ^ i := by linarith
    rw [div_lt_iff₀ hε'] at a
    rw [mul_one_div, div_le_iff₀ J0]; linarith
  obtain ⟨M2, hM2, tr⟩ := track h hc i δ0
  refine ⟨2 ^ i * (M2 * (K * (M1 + 1))), by positivity, fun p hp n hn Ω _ μ _ W => ?_⟩
  set c := M2 * (K * (M1 + 1) * p) with hc'
  have c0 : 0 < c := by positivity
  have n1 : n = 2 ^ i * c := by rw [hn, hc']; ring
  have n0 : 0 < n := by rw [n1]; positivity
  obtain ⟨T, hT, t1, -, t3⟩ := tr (K * (M1 + 1) * p) (by positivity) n n1 W
  have near : ∀ S, W.Sign S → value R - W.score R S ≤ e1 / 2 → ∀ M, n = K * M →
      level R K - W.score (chord R K) S ≤ e1 := fun S hS hv M hM => by
    subst hM
    have hM0 : 0 < M := Nat.pos_of_mul_pos_left n0
    have a1 := level_le_value cone hK0
    have a2 := Walk.score_le_score (W := W) (β := R) (β' := chord R K) (δ := e1) n0 hS
      fun k _ => hK1 K (le_max_right _ _) hK0 _ (node_mem _ _)
    linarith
  refine ⟨T, hT, t1.trans ((min_le_right _ _).trans (by linarith)), fun k hk hks => ?_,
    fun S hS hv => ?_⟩
  · set b := k / c with hb
    have b1 : b * c ≤ k := Nat.div_mul_le_self k c
    have b2 : k < (b + 1) * c := by
      have := Nat.lt_div_mul_add c0 (a := k)
      rw [add_mul, one_mul]; exact this
    have nR : (n : ℝ) = 2 ^ i * c := by rw [n1]; push_cast; ring
    have c0' : (0 : ℝ) < c := by exact_mod_cast c0
    have b1' : (b : ℝ) / 2 ^ i ≤ (k : ℝ) / n := by
      rw [nR, div_le_div_iff₀ J0 (by positivity)]
      have : (b : ℝ) * c ≤ k := by exact_mod_cast b1
      nlinarith
    have b2' : (k : ℝ) / n ≤ ((b + 1 : ℕ) : ℝ) / 2 ^ i := by
      rw [nR, div_le_div_iff₀ (by positivity) J0]
      have : (k : ℝ) ≤ ((b + 1 : ℕ) : ℝ) * c := by exact_mod_cast b2.le
      nlinarith
    have b3 : ((b + 1 : ℕ) : ℝ) / 2 ^ i = (b : ℝ) / 2 ^ i + 1 / 2 ^ i := by push_cast; ring
    have b4 : ((b + 1 : ℕ) : ℝ) / 2 ^ i < 1 := by rw [b3]; linarith
    have b5 : b + 1 < 2 ^ i := by rw [div_lt_one J0] at b4; exact_mod_cast b4
    have g1 := Walk.Gam_mono hT b1
    have g2 := Walk.Gam_mono hT b2.le
    have g3 := (abs_le.1 (t3 b (by omega))).1
    have g4 := (abs_le.1 (t3 (b + 1) b5)).2
    have bn : (0 : ℝ) ≤ (b : ℝ) / 2 ^ i := by positivity
    have g5 := pay_lip h h1 bn b1' (b2'.trans b4.le)
    have g6 := pay_lip h h1 (bn.trans b1') b2' b4.le
    have dδ : δ ≤ ε' / 2 := min_le_right _ _
    have g7 : L * ((k : ℝ) / n - (b : ℝ) / 2 ^ i) ≤ ε' / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) L0).trans i2
    have g8 : L * (((b + 1 : ℕ) : ℝ) / 2 ^ i - (k : ℝ) / n) ≤ ε' / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) L0).trans i2
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨M, hM, hMM⟩ : ∃ M, n = K * M ∧ M1 ≤ M ∧ 0 < M := by
      refine ⟨2 ^ i * (M2 * ((M1 + 1) * p)), by rw [n1, hc']; ring, ?_, by positivity⟩
      have a : M1 + 1 ≤ (M1 + 1) * p := Nat.le_mul_of_pos_right _ hp
      have b : (M1 + 1) * p ≤ M2 * ((M1 + 1) * p) := Nat.le_mul_of_pos_left _ hM2
      have d : M2 * ((M1 + 1) * p) ≤ 2 ^ i * (M2 * ((M1 + 1) * p)) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have a1 := near S hS hv M hM
    have a2 := near T hT (t1.trans (min_le_left _ _)) M hM
    subst hM
    exact hM1 M hMM.1 hMM.2 W S T hS hT a1 a2

end GaussianRounds

#print axioms GaussianRounds.anchor
