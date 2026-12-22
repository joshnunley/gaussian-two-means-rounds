import RoundMinor
import RoundValue

/-! Theorem 1. The largest absolute score and sign score converge to the optimal value `best u`, the
largest training gain of two free centers converges to `u ^ 2 + best u ^ 2`, and a deterministic
procedure with a fixed number of matrix products attains all three limits to any fixed accuracy. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

section single
variable {n d : ℕ}

/-- A vector as a matrix with one column. -/
def single (q : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun j _ => q j

/-- The column of a matrix with one column. -/
def column (Q : Matrix (Fin d) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => Q j 0

lemma single_orth {q : EuclideanSpace ℝ (Fin d)} (hq : ‖q‖ = 1) : (single q)ᵀ * single q = 1 := by
  have a := EuclideanSpace.real_norm_sq_eq q
  rw [hq] at a
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, mul_apply, one_apply_eq]
  simp only [single, transpose_apply, of_apply, ← pow_two]
  rw [← a]; norm_num

lemma column_norm {Q : Matrix (Fin d) (Fin 1) ℝ} (hQ : Qᵀ * Q = 1) : ‖column Q‖ = 1 := by
  have a := EuclideanSpace.real_norm_sq_eq (column Q)
  have c := congrFun (congrFun hQ 0) 0
  rw [mul_apply, one_apply_eq] at c
  simp only [transpose_apply, ← pow_two] at c
  have b : ‖column Q‖ ^ 2 = 1 := by rw [a, ← c]; rfl
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 b

lemma column_inner (X : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin 1) ℝ) (i : Fin n) :
    Inner.inner ℝ (column Q) (rows X i) = (X * Q) i 0 := by
  simp [column, rows, mul_apply, PiLp.inner_apply]

lemma single_inner (X : Matrix (Fin n) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Inner.inner ℝ q (rows X i) = (X * single q) i 0 := column_inner X (single q) i

end single

variable {R : ℝ → ℝ} {u : ℝ} {n d : ℕ → ℕ}

/-- The constant for small groups is harmless when the share is small. -/
lemma share_room {τ A : ℝ} (h : τ < A) : ∃ δ > 0, δ < 1 ∧ ∀ w, 0 ≤ w → w ≤ δ →
    τ * (√w + 1) / √(1 - w) ≤ A := by
  have c : ContinuousAt (fun w : ℝ => τ * (√w + 1) / √(1 - w)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have v : (fun w : ℝ => τ * (√w + 1) / √(1 - w)) 0 < A := by simpa using h
  obtain ⟨δ, h0, hδ⟩ := Metric.eventually_nhds_iff.1 (c.eventually (gt_mem_nhds v))
  refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun w w0 w1 => (hδ ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg w0]
  linarith [w1.trans (min_le_left _ _)]

/-- **Upper bound for two free centers.** -/
theorem free_upper (hP : PressureFormula) (hR : Rate R) (hA : u < total u R) (hu : 0 < u)
    (hg : Access.Growing n d u) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ∃ cp cm, u ^ 2 + total u R ^ 2 + ε ≤ trained (rows X) cp cm}) atTop (𝓝 0) := by
  set A := total u R
  have A0 : 0 < A := hu.trans hA
  set τ := (u + A) / 2 with hτ
  have τu : u < τ := by linarith
  have τA : τ < A := by linarith
  have τ0 : 0 < τ := hu.trans τu
  obtain ⟨δ, δ0, δ1, hδ⟩ := share_room τA
  obtain ⟨ρ₀, r0, hρ⟩ := parts_small hu hg (s := τ / u) ((one_lt_div hu).2 τu)
  set ρ := min δ ρ₀
  have ρ0 : 0 < ρ := lt_min δ0 r0
  have uτ : u ^ 2 < τ ^ 2 := by gcongr
  set η := min 1 (min (τ ^ 2 - u ^ 2) (ε / (4 * A + 6)))
  have η0 : 0 < η := lt_min one_pos (lt_min (by linarith) (by positivity))
  have η1 : η ≤ 1 := min_le_left _ _
  have η2 : η ≤ τ ^ 2 - u ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η * (4 * A + 6) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have ex : ∀ θ, ∃ ξ, 0 ≤ θ → Tested u (fun x => skew θ (x + ξ)) (A + η / 2) := fun θ => by
    by_cases hθ : 0 ≤ θ
    · obtain ⟨ξ, h⟩ := skew_tested hR u hθ (half_pos η0)
      exact ⟨ξ, fun _ => h⟩
    · exact ⟨0, fun h => (hθ h).elim⟩
  choose ξ hξ using ex
  obtain ⟨t, t0, ht⟩ := skew_net ξ (Real.arsinh (1 / ρ)) (ε := η / (A + 2)) (by positivity)
  have E1 := middle_limit hu hg η0
  have E2 := hρ ρ (min_le_right _ _)
  have E3 := score_upper hP hR hu hg one_pos
  have E4 : ∀ θ ∈ t, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      (high (fun x => skew θ (x + ξ θ)) (n k) (d k) (A + η / 2 + η / 2))) atTop (𝓝 0) := fun θ h =>
    test_upper hP (L := Real.exp |θ|) (fun x y => by
        have := skew_lip θ (x + ξ θ) (y + ξ θ)
        rwa [add_sub_add_right_eq_sub] at this)
      (fun x => le_trans (by positivity) (skew_ge θ (x + ξ θ))) (hξ θ (t0 θ h)) (by positivity) hu hg
      (half_pos η0)
  have E5 := tendsto_finsetSum t E4
  rw [Finset.sum_const_zero] at E5
  have lim := (E1.add E2).add (E3.add E5)
  simp only [add_zero] at lim
  have rt := (ratio_sq hg).eventually (gt_mem_nhds (show u ^ 2 < u * τ by nlinarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [rt, hg.large.eventually_ge_atTop 1] with k h1 h2
  have hn := hg.pos k
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  refine le_trans (measure_mono fun X hX => ?_) ((measure_union_le _ _).trans (add_le_add
    (measure_union_le _ _) ((measure_union_le _ _).trans (add_le_add le_rfl
      (measure_biUnion_finset_le t _)))))
  by_contra hc
  simp only [mem_union, not_or, mem_iUnion, not_exists] at hc
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
  obtain ⟨cp, cm, hX⟩ := hX
  rw [mem_ofPred_eq, not_le] at c1
  have m1 := (abs_lt.1 c1).2
  have mτ : ‖middle (rows X)‖ ≤ τ := le_of_sq_le_sq (by linarith) τ0.le
  have score : ∀ q : EuclideanSpace ℝ (Fin (d k)), ‖q‖ = 1 →
      (n k : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ q (rows X i)| < A + 1 := fun q hq => by
    by_contra h
    refine c3 ⟨single q, single_orth hq, ?_⟩
    simpa only [meanOf, single_inner] using not_lt.1 h
  have bound : ∀ S : Finset (Fin (n k)), S.Nonempty → S.card ≤ Sᶜ.card →
      ∀ q : EuclideanSpace ℝ (Fin (d k)), ‖q‖ = 1 → contrast (rows X) S q ≤ A + 2 * η := by
    intro S hS hc q hq
    rcases le_total (share S) ρ with hw | hw
    · have w0 := share_nonneg S
      have w1 := hw.trans (min_le_left _ _)
      have sc : share Sᶜ = 1 - share S := by linarith [share_add hn S]
      have p1 : ‖part (rows X) S‖ ≤ √(share S) * τ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have h3 : mass X S < τ / u * d k * S.card := by
          by_contra h; exact c2 ⟨S, hS, hw, not_lt.1 h⟩
        rw [norm_part, mul_pow, Real.sq_sqrt w0, div_le_iff₀ (by positivity)]
        refine h3.le.trans ?_
        have e : share S * τ ^ 2 * (n k : ℝ) ^ 2 = τ / u * (u * τ * n k) * S.card := by
          unfold share; field_simp
        rw [e]
        have h4 := ((div_lt_iff₀ hn').1 h1).le
        gcongr
      have a := contrast_small hn hS mτ p1 (by rw [sc]; linarith) hq
      rw [sc] at a
      linarith [hδ _ w0 w1]
    · obtain ⟨θ, θ0, -, hθ, key⟩ := contrast_skew (x := rows X) hn hS hc
      have θ1 : θ ≤ Real.arsinh (1 / ρ) := by
        rw [← Real.sinh_le_sinh, Real.sinh_arsinh]; exact hθ ρ ρ0 hw
      obtain ⟨θ', h3, h4⟩ := ht θ ⟨θ0, θ1⟩
      have a1 : (n k : ℝ)⁻¹ * ∑ i, skew θ' (Inner.inner ℝ q (rows X i) + ξ θ') < A + η := by
        by_contra h
        refine c4 θ' h3 ⟨single q, single_orth hq, ?_⟩
        rw [add_assoc, add_halves]
        simpa only [meanOf, single_inner] using not_lt.1 h
      have a2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        h4 (Inner.inner ℝ q (rows X i))) (by positivity : 0 ≤ (n k : ℝ)⁻¹)
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at a2
      have a3 : (n k : ℝ)⁻¹ * (η / (A + 2) * (∑ i, |Inner.inner ℝ q (rows X i)| + n k)) =
          η / (A + 2) * ((n k : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ q (rows X i)| + 1) := by field_simp
      have a4 : η / (A + 2) * ((n k : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ q (rows X i)| + 1) ≤ η := by
        refine (mul_le_mul_of_nonneg_left (show _ ≤ A + 2 by linarith [score q hq])
          (by positivity)).trans (le_of_eq ?_)
        field_simp
      have a5 := key q (ξ θ')
      linarith
  have fin := trained_le (x := rows X) hn (e := EuclideanSpace.single ⟨0, h2⟩ (1 : ℝ)) (by simp)
    bound cp cm
  have : (A + 2 * η) ^ 2 + η ≤ A ^ 2 + η * (4 * A + 5) := by nlinarith
  linarith

/-- What the algorithm of Theorem 1 returns on the matrix `X`, as functions of `X`. These are the entries
of the direction `Q X`, the signs of the rows, and the coordinates of the two centers at distance `c`
from the mean on the line of the direction. -/
def returned (c : ℝ) {n d : ℕ} (Q : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin 1) ℝ) :
    Set (Matrix (Fin n) (Fin d) ℝ → ℝ) :=
  (Access.coords fun X j => Q X j 0) ∪ (Access.coords fun X i => sgn ((X * Q X) i 0)) ∪
    (Access.coords fun X j => (middle (rows X) + c • column (Q X)) j) ∪
      Access.coords fun X j => (middle (rows X) - c • column (Q X)) j

/-- The signs and the centers cost no more than the direction, up to a constant factor. -/
lemma cheap_returned (hn : ∀ k, 1 ≤ n k) (hd : ∀ k, 1 ≤ d k) (c : ℝ) {m : ℕ}
    {P : ∀ k, Access.Procedure Unit (n k) (d k) 1 1} (h : Access.Quick m P) :
    Access.Cheap fun k => returned c ((P k).output m ()) := by
  obtain ⟨J, f, C, hf, h⟩ := h
  refine ⟨J, f, C + 11, hf, fun k => ?_⟩
  obtain ⟨N, T, hN, run, sub⟩ := h k
  set Q := (P k).output m ()
  set O := range f
  have c0 : ∀ c : ℝ, (fun _ => c) ∈ T := fun c => run.sub (Or.inr ⟨c, rfl⟩)
  have cX : ∀ i j, (fun X : Matrix (Fin (n k)) (Fin (d k)) ℝ => X i j) ∈ T := fun i j =>
    run.sub (Or.inl ⟨i, j, rfl⟩)
  have cQ : ∀ j, (fun X => Q X j 0) ∈ T := fun j => sub ⟨j, 0, rfl⟩
  have dir : Access.Gets O T 0 (Access.coords fun X j => Q X j 0) :=
    .of_sub (Access.coords_sub.2 cQ)
  have sg : Access.Gets O T (2 * (n k * d k) + n k * 1)
      (Access.coords fun X i => sgn ((X * Q X) i 0)) := by
    have a := Access.gets_mulVec (O := O) c0 (M := fun X : Matrix (Fin (n k)) (Fin (d k)) ℝ => X)
      (x := fun X j => Q X j 0) (fun i => Access.coords_sub.2 fun j => cX i j)
      (Access.coords_sub.2 cQ)
    have b := Access.gets_coords (O := O) (N := 1) (S := T ∪ Access.coords fun X => X *ᵥ fun j => Q X j 0)
      (v := fun X i => sgn ((X * Q X) i 0)) fun i =>
        Access.gets_pick (Or.inl (c0 0)) (Or.inr ⟨i, rfl⟩) (Or.inl (c0 1)) (Or.inl (c0 (-1)))
    simp only [Fintype.card_fin] at a b
    exact a.then b
  have mid : ∀ j, Access.Gets O T (n k + 1) {fun X => middle (rows X) j} := fun j => by
    have a := Access.gets_sum (O := O) c0 (Finset.univ : Finset (Fin (n k))) (f := fun i X => X i j)
      fun i _ => cX i j
    rw [Finset.card_univ, Fintype.card_fin] at a
    have b := a.then (Access.gets_mul (Or.inl (c0 (n k : ℝ)⁻¹)) (Or.inr rfl))
    have e : (fun X : Matrix (Fin (n k)) (Fin (d k)) ℝ => middle (rows X) j) =
        fun X => (n k : ℝ)⁻¹ * ∑ i, X i j := by
      funext X
      have : middle (rows X) j = (n k : ℝ)⁻¹ * (∑ i, X i) j := by simp [middle, rows]
      exact this.trans (congrArg _ (Finset.sum_apply j _ _))
    rwa [e]
  have part : ∀ j, Access.Gets O T (n k + 1 + 1)
      ({fun X => middle (rows X) j} ∪ {fun X => c * Q X j 0}) := fun j =>
    (mid j).union (Access.gets_mul (c0 c) (cQ j))
  have up : Access.Gets O T (d k * (n k + 1 + 1 + 1))
      (Access.coords fun X j => (middle (rows X) + c • column (Q X)) j) := by
    have := Access.gets_coords (O := O) (S := T) (N := n k + 1 + 1 + 1)
      (v := fun X j => (middle (rows X) + c • column (Q X)) j) fun j =>
        (part j).then (Access.gets_add (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    simpa only [Fintype.card_fin] using this
  have down : Access.Gets O T (d k * (n k + 1 + 1 + 1))
      (Access.coords fun X j => (middle (rows X) - c • column (Q X)) j) := by
    have := Access.gets_coords (O := O) (S := T) (N := n k + 1 + 1 + 1)
      (v := fun X j => (middle (rows X) - c • column (Q X)) j) fun j =>
        (part j).then (Access.gets_sub (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    simpa only [Fintype.card_fin] using this
  obtain ⟨M, hM, U, run', sub'⟩ := ((dir.union sg).union up).union down
  refine ⟨N + M, U, ?_, run.trans run', sub'⟩
  have b1 : n k ≤ n k * d k := Nat.le_mul_of_pos_right _ (hd k)
  have b2 : d k ≤ n k * d k := Nat.le_mul_of_pos_left _ (hn k)
  have b3 : d k * (n k + 1 + 1 + 1) = n k * d k + 3 * d k := by ring
  have b4 : (C + 11) * (n k * d k) = C * (n k * d k) + 11 * (n k * d k) := by ring
  rw [b4]
  omega

/-- **Theorem 1**, from the pressure formula of the companion paper. With `best u` the least total cost of a reciprocal price, the largest absolute score of a direction
and the largest normalized length of a signed sum of rows converge to `best u` in probability, the
largest training gain of two centers converges to `u ^ 2 + best u ^ 2`, and for every accuracy one
deterministic procedure with a fixed number of matrix products, one column each, attains all three.
Its direction is stable, in the sense that it is nearly the same on two Gaussian samples of correlation
near one. The direction gives the signs, and the centers at distance `best u` from the mean on its line.
The direction, the signs and the centers are all found with `O(n d)` operations on real numbers. -/
theorem optimization (hP : PressureFormula) (hu : 0 < u)
    (hg : Access.Growing n d u) (hd : ∀ k, 1 ≤ d k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ∃ q : Matrix (Fin (d k)) (Fin 1) ℝ, qᵀ * q = 1 ∧ best u + ε ≤ absScore (X * q)})
        atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ∃ s : Fin (n k) → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ best u + ε ≤ signScore X s})
        atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ∃ cp cm, u ^ 2 + best u ^ 2 + ε ≤ trained (rows X) cp cm}) atTop (𝓝 0) ∧
      ∃ (m : ℕ) (P : ∀ k, Access.Procedure Unit (n k) (d k) 1 1), Access.Stable m P ∧
        Access.Cheap (fun k => returned (best u) ((P k).output m ())) ∧
        Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
          {X | absScore (X * (P k).output m () X) < best u - ε ∨
            signScore X (fun i => sgn ((X * (P k).output m () X) i 0)) < best u - ε ∨
            trained (rows X) (middle (rows X) + best u • column ((P k).output m () X))
              (middle (rows X) - best u • column ((P k).output m () X)) <
                u ^ 2 + best u ^ 2 - ε}) atTop (𝓝 0) := by
  have gt := best_gt hu
  set A := best u with hA
  have A0 : 0 < A := hu.trans gt
  obtain ⟨R, hR, e⟩ := exists_best hu
  have up := (absolute_score hP hu hg hd hε).1
  refine ⟨up, (sign_limit hP hu hg hd hε).1, ?_, ?_⟩
  · have a := free_upper hP hR.1 (by rw [e]; exact gt) hu hg hε
    rwa [e] at a
  set η := ε / (4 * A + 1)
  have η0 : 0 < η := by positivity
  have η1 : η * (4 * A + 1) = ε := by simp only [η]; field_simp
  have ηε : η ≤ ε := by nlinarith
  obtain ⟨m, P, sP, qP, h⟩ := (absolute_score hP hu hg hd η0).2
  refine ⟨m, P, sP, cheap_returned (fun k => hg.pos k) hd A qP, ?_⟩
  have lim := h.add (middle_limit hu hg η0)
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le) fun k =>
    (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_contra hc
  rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_or, not_lt, not_lt, not_le] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  set Q := (P k).output m () X
  have oQ : Qᵀ * Q = 1 := (P k).orth _
  have hn := hg.pos k
  have c4 := (abs_lt.1 c3).1
  rcases hX with hX | hX | hX
  · linarith
  · linarith [absScore_le_sign X oQ]
  · have a := trained_ge (x := rows X) hn (column_norm oQ) A0.le
    have b1 : (n k : ℝ)⁻¹ * ∑ i, |Inner.inner ℝ (column Q) (rows X i)| = absScore (X * Q) := by
      simp only [column_inner]; rfl
    have b2 : Inner.inner ℝ (column Q) (middle (rows X)) = (n k : ℝ)⁻¹ * ∑ i, (X * Q) i 0 := by
      rw [middle, real_inner_smul_right, inner_sum]; simp only [column_inner]
    rw [b1, b2] at a
    have b3 : A - 2 * η ≤ absScore (X * Q) - |(n k : ℝ)⁻¹ * ∑ i, (X * Q) i 0| := by linarith
    have b4 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ 2 * A)
    have b5 : 2 * A * (A - 2 * η) = 2 * A ^ 2 - 4 * A * η := by ring
    linarith

end GaussianRounds

#print axioms GaussianRounds.free_upper
#print axioms GaussianRounds.optimization
