import RoundMargin
import RoundTest

/-! Smallest margins of exact fits: for the direction with the largest absolute score, the smallest
absolute projection, and for the best two centers, the smallest distance to their bisector, both
converge to `u ^ 2 / A` in probability. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal

noncomputable section

namespace GaussianRounds

open Access.Exposure

variable {u : ℝ} {n d : ℕ → ℕ} {ν : Measure ℝ}

/-- **All rows at once** have squared length close to `u ^ 2 n`. -/
theorem rows_all (hu : 0 < u) (hg : Access.Growing n d u) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ∃ i, ε * n k ≤ |‖rows X i‖ ^ 2 - u ^ 2 * n k|}) atTop (𝓝 0) := by
  set τ := min (1 / 2) (ε / (4 * u ^ 2)) with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 / 2 := min_le_left _ _
  have τ2 : τ * (2 * u ^ 2) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
    field_simp; norm_num
  set r := min (rate (1 + τ)) (rate (1 - τ))
  have r0 : 0 < r := lt_min (rate_pos (by linarith) (by linarith))
    (rate_pos (by linarith) (by linarith))
  refine Access.tendsto_of_small fun η hη => ?_
  have rt := (Metric.tendsto_nhds.1 (ratio_sq hg)) (min (u ^ 2 / 2) (ε / 2)) (by positivity)
  filter_upwards [Access.exp_small (half_pos r0) hg.large (show 0 < η * (u ^ 2 * r / 8) by positivity),
    rt] with k h1 h2
  have hn := hg.pos k
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  rw [Real.dist_eq] at h2
  have h3 := abs_lt.1 (h2.trans_le (min_le_left _ _))
  have h4 := abs_lt.1 (h2.trans_le (min_le_right _ _))
  have nd : u ^ 2 / 2 * n k ≤ d k := ((lt_div_iff₀ hn').1 (by linarith [h3.1])).le
  -- the sum of the probabilities
  have total : (n k : ℝ) * (2 * Real.exp (-(d k * r))) ≤ η := by
    have a : (d k : ℝ) * (r / 2) ≤ Real.exp (r / 2 * d k) := by
      have := Real.add_one_le_exp (r / 2 * d k); linarith
    have b : Real.exp (-(d k * r)) = Real.exp (-(r / 2 * d k)) * Real.exp (-(r / 2 * d k)) := by
      rw [← Real.exp_add]; congr 1; ring
    have c : Real.exp (r / 2 * d k) * Real.exp (-(r / 2 * d k)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e0 := Real.exp_pos (-(r / 2 * d k))
    have f : (d k : ℝ) * (r / 2) * Real.exp (-(r / 2 * d k)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right a e0.le).trans c.le
    have g : u ^ 2 * r / 4 * n k * Real.exp (-(r / 2 * d k)) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ e0.le) f
      have := mul_le_mul_of_nonneg_right nd (half_pos r0).le
      linarith
    have m := mul_le_mul g h1 e0.le zero_le_one
    rw [one_mul] at m
    have q0 : 0 < u ^ 2 * r / 8 := by positivity
    refine le_of_mul_le_mul_right ?_ q0
    rw [b]
    linarith
  have each : ∀ i : Fin (n k), gmat (Fin (n k)) (Fin (d k))
      {X | ε * n k ≤ |‖rows X i‖ ^ 2 - u ^ 2 * n k|} ≤
        ENNReal.ofReal (2 * Real.exp (-(d k * r))) := fun i => by
    have hS : ({i} : Finset (Fin (n k))).Nonempty := Finset.singleton_nonempty i
    have small : ∀ s, r ≤ rate s → ENNReal.ofReal (Real.exp (-(d k * rate s))) ≤
        ENNReal.ofReal (Real.exp (-(d k * r))) := fun s hs => by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (d k))
      linarith
    have a1 := (group_upper (d k) hS (s := 1 + τ) (by linarith)).trans (small _ (min_le_left _ _))
    have a2 := (group_lower (d k) hS (s := 1 - τ) (by linarith) (by linarith)).trans
      (small _ (min_le_right _ _))
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at a1 a2
    have ex := (Real.exp_pos (-(d k * r))).le
    refine le_trans (measure_mono fun X hX => ?_) ((measure_union_le _ _).trans ((add_le_add a1 a2).trans
      (le_of_eq (by rw [← ENNReal.ofReal_add ex ex, two_mul]))))
    by_contra hc
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_le, not_le] at hc
    have e : ‖rows X i‖ ^ 2 = mass X {i} := by
      have t : ∑ l ∈ ({i} : Finset (Fin (n k))), X l = X i :=
        Finset.sum_singleton (M := Fin (d k) → ℝ) (fun l => X l) i
      rw [EuclideanSpace.real_norm_sq_eq, mass, t, dotProduct]
      exact Finset.sum_congr rfl fun j _ => pow_two _
    rw [mem_ofPred_eq, e] at hX
    have c1 := (div_lt_iff₀ hn').1 (show (d k : ℝ) / n k < u ^ 2 + ε / 2 by linarith [h4.2])
    have c2 := (lt_div_iff₀ hn').1 (show u ^ 2 - ε / 2 < (d k : ℝ) / n k by linarith [h4.1])
    have c3 := (div_lt_iff₀ hn').1 (show (d k : ℝ) / n k < 2 * u ^ 2 by
      linarith [h3.2, sq_nonneg u, pow_pos hu 2])
    have c4 : τ * d k ≤ ε / 2 * n k := by
      have a := mul_le_mul_of_nonneg_left c3.le τ0.le
      have b := mul_le_mul_of_nonneg_right τ2 hn'.le
      linarith
    refine absurd hX (not_le.2 (abs_lt.2 ⟨?_, ?_⟩)) <;> linarith [hc.1, hc.2]
  have cover : {X : Matrix (Fin (n k)) (Fin (d k)) ℝ | ∃ i, ε * n k ≤ |‖rows X i‖ ^ 2 - u ^ 2 * n k|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin (n k))), {X | ε * n k ≤ |‖rows X i‖ ^ 2 - u ^ 2 * n k|} := by
    ext X; simp
  rw [cover]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => each i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal total

/-- Projections close to the limit law have an entry near the edge of its support. -/
lemma law_reach (hν : LimitLaw u ν) (hu : 0 < u) {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∀ (n : ℕ)
    (Y : Matrix (Fin n) (Fin 1) ℝ), Access.W2 (Access.rowLaw Y) (upright ν) < ENNReal.ofReal c →
      ∃ i, |Y i 0| < u ^ 2 / best u + δ := by
  have := hν.prob
  have A0 : 0 < best u := hu.trans (best_gt hu)
  set T := u ^ 2 / best u + δ
  have T0 : 0 < T := by positivity
  set φ : ℝ → ℝ := fun x => max (T - |x|) 0 with hφ
  have lφ : Lip 1 φ := fun x y => by
    rw [one_mul]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have e : T - |x| - (T - |y|) = |y| - |x| := by ring
    rw [e, abs_sub_comm x y]
    exact abs_abs_sub_abs_le_abs_sub y x
  have c : Continuous φ := by fun_prop
  have nn : ∀ x, 0 ≤ φ x := fun x => le_max_right _ _
  have b : ∀ x, φ x ≤ T := fun x => max_le (by linarith [abs_nonneg x]) T0.le
  have iφ : Integrable φ ν := Integrable.of_bound c.aestronglyMeasurable T
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (nn x)]; exact b x)
  have pos : 0 < ∫ x, φ x ∂ν := by
    refine lt_of_le_of_ne (integral_nonneg nn) fun h => ?_
    have z := (integral_eq_zero_iff_of_nonneg nn iφ).1 h.symm
    have mem : u ^ 2 / best u ∈ ν.support := by
      rw [hν.supp, mem_ofPred_eq]; exact le_abs_self _
    refine Measure.notMem_support_iff_exists.2 ⟨{x | φ x ≠ 0}, ?_, ae_iff.1 z⟩ mem
    refine (isOpen_ne_fun c continuous_const).mem_nhds ?_
    have e0 : 0 ≤ u ^ 2 / best u := by positivity
    have : 0 < φ (u ^ 2 / best u) := lt_max_of_lt_left (by
      rw [abs_of_nonneg e0]; simp only [T]; linarith)
    exact this.ne'
  refine ⟨∫ x, φ x ∂ν, pos, fun n Y hY => ?_⟩
  have := upright_prob hν
  by_contra hc
  have hc' : ∀ i, T ≤ |Y i 0| := fun i => by
    by_contra h; exact hc ⟨i, not_le.1 h⟩
  -- with a slightly smaller distance the average of the tent is positive
  obtain ⟨s, s0, s1, s2⟩ : ∃ s, 0 < s ∧ s < ∫ x, φ x ∂ν ∧
      Access.W2 (Access.rowLaw Y) (upright ν) < ENNReal.ofReal s := by
    obtain ⟨a, h1, h2⟩ := exists_between hY
    have at' : a ≠ ⊤ := (h2.trans_le le_top).ne
    refine ⟨a.toReal, ENNReal.toReal_pos (bot_le.trans_lt h1).ne' at', ?_, by rwa [ENNReal.ofReal_toReal at']⟩
    rwa [← ENNReal.ofReal_toReal at', ENNReal.ofReal_lt_ofReal_iff pos] at h2
  have near := lip_near lφ (upright_mem hν) s0 s2
  rw [upright_int ν c.measurable, ← colLaw_up, upright_int _ c.measurable, colLaw_int Y c.measurable] at near
  have zero : meanOf φ Y = 0 := by
    rw [meanOf, Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    exact max_eq_right (by linarith [hc' i])
  rw [zero] at near
  linarith

/-- **Exact direction.** The smallest absolute projection on a direction with the largest absolute score
converges to `u ^ 2 / A` in probability. -/
theorem direction_margin (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u)
    (hd : ∀ k, 1 ≤ d k) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ q : Matrix (Fin (d k)) (Fin 1) ℝ,
      qᵀ * q = 1 ∧ (∀ q' : Matrix (Fin (d k)) (Fin 1) ℝ, q'ᵀ * q' = 1 → absScore (X * q') ≤ absScore (X * q)) ∧
        δ ≤ |(⨅ i, |(X * q) i 0|) - u ^ 2 / best u|}) atTop (𝓝 0) := by
  have A0 : 0 < best u := hu.trans (best_gt hu)
  obtain ⟨ν, hν, -⟩ := limit_law hP hu
  obtain ⟨c, c0, reach⟩ := law_reach hν hu hδ
  obtain ⟨ε, ε0, far⟩ := law_near hP hu hg hd hν (half_pos c0)
  set A := best u with hA
  -- a small loss
  obtain ⟨e, e0, low⟩ : ∃ e > 0, u ^ 2 / A - δ < (u ^ 2 - e) / (A + e) := by
    have cont : ContinuousAt (fun e : ℝ => (u ^ 2 - e) / (A + e)) 0 :=
      (by fun_prop : ContinuousAt (fun e : ℝ => u ^ 2 - e) 0).div (by fun_prop) (by simpa using A0.ne')
    have h : ∀ᶠ e in 𝓝 (0 : ℝ), u ^ 2 / A - δ < (u ^ 2 - e) / (A + e) :=
      cont.eventually (lt_mem_nhds (by simp only [sub_zero, add_zero]; linarith))
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨r / 2, half_pos r0, hr (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos r0)]; linarith)⟩
  obtain ⟨up, -, -, m, P, -, -, att⟩ := optimization hP hu hg hd (lt_min e0 ε0)
  have lim := ((rows_all hu hg e0).add up).add (att.add far)
  simp only [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le) fun k => ?_
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add
    (measure_union_le _ _) (measure_union_le _ _)))
  rintro X ⟨q, hq, hmax, off⟩
  by_contra hc
  simp only [mem_union, not_or] at hc
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
  have hn := hg.pos k
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  have : Nonempty (Fin (n k)) := ⟨⟨0, hn⟩⟩
  rw [mem_ofPred_eq, not_or, not_lt] at c3
  have near : A - ε ≤ absScore (X * q) := by
    have a := hmax ((P k).output m () X) ((P k).orth _)
    have b := c3.1
    have := min_le_right e ε
    exact le_trans (by linarith) (b.trans a)
  have high : absScore (X * q) ≤ A + e := by
    by_contra h
    exact c2 ⟨q, hq, by linarith [not_le.1 h, min_le_left e ε]⟩
  have W : Access.W2 (Access.rowLaw (X * q)) (upright ν) < ENNReal.ofReal c := by
    refine lt_of_le_of_lt (not_lt.1 fun h => c4 ⟨q, hq, near, h⟩) ?_
    exact (ENNReal.ofReal_lt_ofReal_iff c0).2 (by linarith)
  obtain ⟨i, hi⟩ := reach _ _ W
  have bd : BddBelow (range fun i => |(X * q) i 0|) := ⟨0, by rintro _ ⟨j, rfl⟩; exact abs_nonneg _⟩
  have t1 := (ciInf_le bd i).trans_lt hi
  -- lower bound
  have L : ∑ j, |Inner.inner ℝ (column q) (rows X j)| = n k * absScore (X * q) := by
    simp only [column_inner]; rw [absScore]; field_simp
  have t2 : (u ^ 2 - e) / (A + e) ≤ ⨅ i, |(X * q) i 0| := le_ciInf fun j => by
    have a := flip_gap (x := rows X) (column_norm hq) (fun q' h => by
      have b := hmax _ (single_orth h)
      have b' := mul_le_mul_of_nonneg_left b hn'.le
      rw [L]
      refine le_trans (le_of_eq ?_) b'
      simp only [single_inner]; rw [absScore]; field_simp) j
    rw [L, column_inner] at a
    have r : (u ^ 2 - e) * n k ≤ ‖rows X j‖ ^ 2 := by
      by_contra h
      refine c1 ⟨j, ?_⟩
      have := neg_abs_le (‖rows X j‖ ^ 2 - u ^ 2 * n k)
      linarith [not_le.1 h]
    rw [div_le_iff₀ (by linarith)]
    have s := mul_le_mul_of_nonneg_right high (abs_nonneg ((X * q) j 0))
    refine le_of_mul_le_mul_right ?_ hn'
    have s' := mul_le_mul_of_nonneg_right s hn'.le
    linarith
  exact absurd off (not_le.2 (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- Squared distances of the rows to bounded centers. -/
lemma center_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x c : E} {N u K η : ℝ}
    (hη : 0 < η) (hN : 0 ≤ N) (hc : ‖c‖ ≤ K) (hx : |‖x‖ ^ 2 - u ^ 2 * N| ≤ min (η / 4) 1 * N)
    (big : K ^ 2 * (4 * (u ^ 2 + 1) / η + 1) ≤ η / 2 * N) :
    |‖x - c‖ ^ 2 - u ^ 2 * N| ≤ η * N := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have y1 := mul_le_mul_of_nonneg_right (min_le_left (η / 4) 1) hN
  have y2 := mul_le_mul_of_nonneg_right (min_le_right (η / 4) 1) hN
  have v0 : 0 < u ^ 2 + 1 := by positivity
  have c2 : ‖c‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have cross : 2 * |Inner.inner ℝ x c| ≤ η / 4 * N + K ^ 2 * (4 * (u ^ 2 + 1) / η) := by
    have a := abs_real_inner_le_norm x c
    set β := η / (4 * (u ^ 2 + 1)) with hβ
    have β0 : 0 < β := by positivity
    have b : 2 * (‖x‖ * ‖c‖) ≤ β * ‖x‖ ^ 2 + ‖c‖ ^ 2 / β := by
      have h := sq_nonneg (β * ‖x‖ - ‖c‖)
      have e : β * ‖x‖ ^ 2 + ‖c‖ ^ 2 / β - 2 * (‖x‖ * ‖c‖) = (β * ‖x‖ - ‖c‖) ^ 2 / β := by
        field_simp; ring
      have := div_nonneg h β0.le
      linarith
    have b1 : β * ‖x‖ ^ 2 ≤ η / 4 * N := by
      refine (mul_le_mul_of_nonneg_left (show ‖x‖ ^ 2 ≤ (u ^ 2 + 1) * N by linarith) β0.le).trans
        (le_of_eq ?_)
      rw [hβ]; field_simp
    have b2 : ‖c‖ ^ 2 / β ≤ K ^ 2 * (4 * (u ^ 2 + 1) / η) := by
      have e : ‖c‖ ^ 2 / β = ‖c‖ ^ 2 * (4 * (u ^ 2 + 1) / η) := by rw [hβ]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right c2 (by positivity)
    linarith
  obtain ⟨z1, z2⟩ := abs_le.1 (le_refl |(Inner.inner ℝ x c : ℝ)|)
  rw [norm_sub_sq_real, abs_le]
  constructor <;> linarith [sq_nonneg ‖c‖]

/-- **Exact centers.** The smallest distance of a point to the bisector of the best two centers converges to
`u ^ 2 / A` in probability. -/
theorem center_margin (hP : PressureFormula) (hu : 0 < u) (hg : Access.Growing n d u)
    (hd : ∀ k, 1 ≤ d k) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ cp cm,
      (∀ cp' cm', trained (rows X) cp' cm' ≤ trained (rows X) cp cm) ∧
        δ ≤ |(⨅ i, Metric.infDist (rows X i) (bisector cp cm)) - u ^ 2 / best u|}) atTop (𝓝 0) := by
  have A0 : 0 < best u := hu.trans (best_gt hu)
  obtain ⟨ν, hν, -⟩ := limit_law hP hu
  obtain ⟨c, c0, reach⟩ := law_reach hν hu (half_pos hδ)
  -- a small loss
  obtain ⟨e, e0, low⟩ : ∃ e > 0, u ^ 2 / best u - δ < (4 * u ^ 2 - 20 * e) / (4 * (best u + e)) := by
    have cont : ContinuousAt (fun e : ℝ => (4 * u ^ 2 - 20 * e) / (4 * (best u + e))) 0 :=
      (by fun_prop : ContinuousAt (fun e : ℝ => 4 * u ^ 2 - 20 * e) 0).div (by fun_prop)
        (by simpa using A0.ne')
    have h : ∀ᶠ e in 𝓝 (0 : ℝ), u ^ 2 / best u - δ < (4 * u ^ 2 - 20 * e) / (4 * (best u + e)) := by
      refine cont.eventually (lt_mem_nhds ?_)
      simp only [mul_zero, sub_zero, add_zero]
      rw [mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
      linarith
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨r / 2, half_pos r0, hr (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos r0)]; linarith)⟩
  set A := best u with hA
  set β := min (min e 1) (min (δ / 4) (c / 2))
  have β0 : 0 < β := by positivity
  have b1 : β ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : β ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have b3 : β ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have b4 : β ≤ c / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε, ε0, place⟩ := centers_near hP hu hg hd hν β0
  obtain ⟨-, -, -, m, P, -, -, att⟩ := optimization hP hu hg hd ε0
  have lim := ((rows_all hu hg (show 0 < min (e / 4) 1 by positivity)).add
    (middle_limit hu hg one_pos)).add (att.add place)
  simp only [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => bot_le) ?_
  set K := u + 1 + A + 1
  have big := (tendsto_natCast_atTop_atTop (R := ℝ).comp (rows_large hg hu)).eventually_ge_atTop
    (K ^ 2 * (4 * (u ^ 2 + 1) / e + 1) / (e / 2))
  filter_upwards [big] with k hk
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add
    (measure_union_le _ _) (measure_union_le _ _)))
  rintro X ⟨cp, cm, hmax, off⟩
  by_contra hc
  simp only [mem_union, not_or] at hc
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
  have hn := hg.pos k
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  have : Nonempty (Fin (n k)) := ⟨⟨0, hn⟩⟩
  rw [mem_ofPred_eq, not_or, not_or, not_lt, not_lt, not_lt] at c3
  rw [mem_ofPred_eq, not_le] at c2
  have pl : Placed u ν β X cp cm := by
    by_contra h; exact c4 ⟨cp, cm, c3.2.2.trans (hmax _ _), h⟩
  obtain ⟨q, r, hq, r0, hr, -, p1, p2, p3, -, W⟩ := pl
  have mb : ‖middle (rows X)‖ ≤ u + 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := (abs_lt.1 c2).2
    nlinarith
  have Aq : ‖A • q‖ = A := by rw [norm_smul, hq, mul_one, Real.norm_eq_abs, abs_of_pos A0]
  have n1 : ‖cp‖ ≤ K := by
    have a := norm_add_le (cp - (middle (rows X) + A • q)) (middle (rows X) + A • q)
    rw [sub_add_cancel] at a
    have b := norm_add_le (middle (rows X)) (A • q)
    linarith
  have n2 : ‖cm‖ ≤ K := by
    have a := norm_add_le (cm - (middle (rows X) - A • q)) (middle (rows X) - A • q)
    rw [sub_add_cancel] at a
    have b := norm_sub_le (middle (rows X)) (A • q)
    linarith
  have r1 : r ≤ 2 * (A + e) := by
    have a : ‖cp - cm‖ = r := by rw [hr, norm_smul, hq, mul_one, Real.norm_eq_abs, abs_of_pos r0]
    have b : cp - cm = (cp - (middle (rows X) + A • q)) - (cm - (middle (rows X) - A • q)) +
      (2 : ℝ) • (A • q) := by module
    have d1 := norm_add_le ((cp - (middle (rows X) + A • q)) - (cm - (middle (rows X) - A • q)))
      ((2 : ℝ) • (A • q))
    have d2 := norm_sub_le (cp - (middle (rows X) + A • q)) (cm - (middle (rows X) - A • q))
    rw [← b, a, norm_smul, Aq, Real.norm_eq_abs, abs_two] at d1
    linarith
  have mid : |Inner.inner ℝ q ((1 / 2 : ℝ) • (cp + cm))| ≤ δ / 2 := by
    have a : (1 / 2 : ℝ) • (cp + cm) = middle (rows X) +
        (1 / 2 : ℝ) • ((cp - (middle (rows X) + A • q)) + (cm - (middle (rows X) - A • q))) := by module
    rw [a, inner_add_right]
    refine (abs_add_le _ _).trans ?_
    have b := abs_real_inner_le_norm q
      ((1 / 2 : ℝ) • ((cp - (middle (rows X) + A • q)) + (cm - (middle (rows X) - A • q))))
    rw [hq, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at b
    have d := norm_add_le (cp - (middle (rows X) + A • q)) (cm - (middle (rows X) - A • q))
    linarith
  -- upper bound
  obtain ⟨i, hi⟩ := reach _ (X * single q) (W.trans_lt ((ENNReal.ofReal_lt_ofReal_iff c0).2 (by linarith)))
  rw [← single_inner] at hi
  have dist : ∀ j, Metric.infDist (rows X j) (bisector cp cm) =
      |Inner.inner ℝ q (rows X j) - Inner.inner ℝ q ((1 / 2 : ℝ) • (cp + cm))| := fun j => by
    rw [bisector_dist hq r0 hr, dist_line hr, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * r)]
    field_simp
  have bd : BddBelow (range fun j => Metric.infDist (rows X j) (bisector cp cm)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact Metric.infDist_nonneg⟩
  have t1 : (⨅ j, Metric.infDist (rows X j) (bisector cp cm)) < u ^ 2 / A + δ := by
    refine (ciInf_le bd i).trans_lt ?_
    simp only [dist]
    have := abs_sub (Inner.inner ℝ q (rows X i) : ℝ) (Inner.inner ℝ q ((1 / 2 : ℝ) • (cp + cm)))
    linarith
  -- lower bound
  have hk' : K ^ 2 * (4 * (u ^ 2 + 1) / e + 1) ≤ e / 2 * n k := by
    have := (div_le_iff₀ (half_pos e0)).1 hk
    simp only [Function.comp] at this
    linarith
  have t2 : (4 * u ^ 2 - 20 * e) / (4 * (A + e)) ≤ ⨅ j, Metric.infDist (rows X j) (bisector cp cm) :=
    le_ciInf fun j => by
      have hx : |‖rows X j‖ ^ 2 - u ^ 2 * n k| ≤ min (e / 4) 1 * n k := by
        by_contra h; exact c1 ⟨j, (not_le.1 h).le⟩
      have a := fit_gap (x := rows X) hn hmax e0.le j (center_dist e0 hn'.le n1 hx hk')
        (center_dist e0 hn'.le n2 hx hk')
      rw [bisector_dist hq r0 hr]
      exact div_le_div₀ (abs_nonneg _) a (by positivity) (by linarith)
  exact absurd off (not_le.2 (abs_lt.2 ⟨by linarith, by linarith⟩))

end GaussianRounds

#print axioms GaussianRounds.direction_margin
#print axioms GaussianRounds.center_margin
