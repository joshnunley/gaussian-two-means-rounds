import RoundSkewLoss
import RoundRound

/-! The loss of a delayed displacement on a fine grid for the skew score of any two groups. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {R γ : ℝ → ℝ} {u : ℝ} {l : ℕ → ℝ} {d : ℕ → ℝ≥0}

lemma run_mirror (f : ℝ → ℝ) (n : ℕ) : ∀ k x,
    run l d (fun y => f (-y)) k n x = run l d f k n (-x) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro k x
    have e : run l d (fun y => f (-y)) (k + 1) n = fun y => run l d f (k + 1) n (-y) :=
      funext (ih (k + 1))
    rw [run_succ, run_succ, e, back, back, heat_flip, heat_flip]

lemma skew_mirror (θ : ℝ) : skew (-θ) = fun y => skew θ (-y) := by
  ext y; unfold skew; rw [Real.cosh_neg, Real.sinh_neg, abs_neg]; ring

lemma slack_mirror (θ y : ℝ) : slack R (-θ) (-y) = slack R θ y := by
  unfold slack widen; rw [Real.cosh_neg, Real.sinh_neg, abs_neg, abs_neg, neg_sq]

/-- Slopes of an admissible price on a grid. -/
lemma slow_rate (h : Rate R) {r : ℕ} (hr : 0 < r) : Slow r (slope R (8 * r)) (8 * R 0) (R 0) where
  nonneg := slope_nonneg h.toCone _
  mono _ _ hij hj := slope_mono h.toCone hij hj
  le i hi := by
    have r0 : (0 : ℝ) < r := by exact_mod_cast hr
    have i7 : (i : ℝ) + 1 ≤ 7 * r := by exact_mod_cast hi
    have e1 : node (8 * r) i = i / (8 * r : ℕ) := node_of_le (by omega)
    have e2 : node (8 * r) (i + 1) = ((i + 1 : ℕ) : ℝ) / (8 * r : ℕ) := node_of_le (by omega)
    have a := drop_le h (s := 7 / 8) (node_mem (8 * r) i).1 (node_mono _ i.le_succ) (by
      rw [e2, div_le_iff₀ (by push_cast; positivity)]; push_cast; linarith) (by norm_num)
    have e3 : node (8 * r) (i + 1) - node (8 * r) i = 1 / (8 * r : ℕ) := by
      rw [e1, e2]; push_cast; ring
    rw [e3] at a
    unfold slope
    have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (8 * r) : (0 : ℝ) ≤ (8 * r : ℕ))
    refine b.trans (le_of_eq ?_)
    have : ((8 * r : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
    field_simp; norm_num
  sum := by
    have a := slope_sum (β := R) (by omega : 0 < 8 * r) (8 * r)
    simp only [mesh_coe]
    rw [a]
    linarith [h.toCone.nonneg (node_mem (8 * r) (8 * r))]

/-- Best starting points for nearly balanced groups are close to the origin. -/
theorem near_start {L B ε : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ θ₁ > 0, ∀ r > 0, ∀ l, Slow r l L B → ∀ θ, 0 ≤ θ → θ ≤ θ₁ → ∃ y,
      run l (mesh (8 * r)) (skew θ) 0 (8 * r) y ≤ run l (mesh (8 * r)) (fun x => |x|) 0 (8 * r) 0 ∧
        slack R θ y ≤ ε := by
  set D := Real.cosh 1
  have D0 : 0 < D := Real.cosh_pos _
  set E := Real.exp 1
  have E0 : 0 < E := Real.exp_pos _
  set z₀ := ε / (2 * E)
  have z0 : 0 < z₀ := by positivity
  obtain ⟨c, c0, hc⟩ := rise (L := L * D) (B := B * D) (z := z₀) (by positivity) z0
  have cont : Continuous fun θ : ℝ => (Real.cosh θ - 1) + Real.sinh θ * B * E + R 0 / 2 * widen θ := by
    unfold widen
    have := Real.continuous_cosh
    have := Real.continuous_sinh
    fun_prop
  have at0 : (Real.cosh 0 - 1) + Real.sinh 0 * B * E + R 0 / 2 * widen 0 = 0 := by simp [widen]
  have ev := (cont.tendsto 0).eventually (gt_mem_nhds (at0.trans_lt (half_pos hε)))
  have ev2 := (Real.continuous_sinh.tendsto 0).eventually (gt_mem_nhds (Real.sinh_zero.trans_lt c0))
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.1 (ev.and ev2)
  refine ⟨min 1 (ρ / 2), by positivity, fun r hr l h θ hθ hθ1 => ?_⟩
  have t1 : θ ≤ 1 := hθ1.trans (min_le_left _ _)
  obtain ⟨s1, s2⟩ := hρ (y := θ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ]
    linarith [hθ1.trans (min_le_right _ _)])
  have hl := h.nonneg
  have hd := mesh_ne (N := 8 * r) (by omega)
  have cp := Real.cosh_pos θ
  have sn : 0 ≤ Real.sinh θ := Real.sinh_nonneg_iff.2 hθ
  have cs : Real.cosh θ ≤ D := Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hθ, abs_one])
  have sl := h.scale cp.le cs hL
  have low := hc r hr _ sl
  have sum := h.sum
  have ss : 0 ≤ ∑ i ∈ Finset.range (8 * r), l i * (mesh (8 * r) i : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (mesh (8 * r) i).2
  obtain ⟨N, hN⟩ : ∃ N, 8 * r = N + 1 := ⟨8 * r - 1, by omega⟩
  generalize mesh (8 * r) = d at *
  rw [hN] at *
  obtain ⟨x, hx, h1⟩ := skew_drop (l := l) (d := d) hl hd N 0 (κ := 0) le_rfl hθ fun t ht x hx h0 => by
    rw [neg_zero]; exact turned_nonpos hl hd ht.1 N 0 hx h0
  have h2 := h1 0
  rw [skew_zero, zero_mul, sub_zero] at h2
  refine ⟨x, h2, ?_⟩
  obtain ⟨z, e1, e2, -⟩ := turned_eq hl hd N 0 hx
  rw [zero_add, ← Finset.range_eq_Ico] at e1
  set l' : ℕ → ℝ := fun i => l i * Real.cosh θ
  have mh := hit_mono (l := l') (d := d) sl.nonneg hd 0 (N + 1)
  set g := hit l' d 0 (N + 1) z - hit l' d 0 (N + 1) (-z)
  have g0 : 0 ≤ g := by
    by_contra hn
    have := mul_neg_of_pos_of_neg cp (not_le.1 hn)
    linarith
  have g1 : g ≤ Real.sinh θ := by
    rw [← e2]; exact le_mul_of_one_le_left g0 (Real.one_le_cosh θ)
  have zu : z ≤ z₀ := by
    by_contra hn
    have a := mh (not_le.1 hn).le
    have b := mh (neg_le_neg (not_le.1 hn).le)
    simp only [g] at g1
    linarith
  have zl : -z₀ ≤ z := by
    by_contra hn
    have a := mh (not_le.1 hn).le
    have b := mh (by linarith [not_le.1 hn] : z₀ ≤ -z)
    simp only [g] at g0
    linarith
  set tot := ∑ i ∈ Finset.range (N + 1), l i * (d i : ℝ)
  have xb : |x| ≤ z₀ + Real.sinh θ * B := by
    have b1 := mul_le_mul_of_nonneg_left sum sn
    have b2 := mul_nonneg sn ss
    rw [abs_le]
    constructor <;> linarith
  have ex : Real.cosh θ + |Real.sinh θ| ≤ E := by
    rw [cosh_sinh, abs_of_nonneg hθ]; exact Real.exp_le_exp.2 t1
  have b3 : |x| * (Real.cosh θ + |Real.sinh θ|) ≤ (z₀ + Real.sinh θ * B) * E :=
    mul_le_mul xb ex (by positivity) (by positivity)
  have b4 : z₀ * E = ε / 2 := by simp only [z₀]; field_simp
  unfold slack
  linarith

/-- Starting points for all parameters. -/
theorem starts {L B ε : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ η > 0, ∀ r > 0, ∀ l, Slow r l L B → ∀ θ, ∃ y,
      run l (mesh (8 * r)) (skew θ) 0 (8 * r) y ≤ run l (mesh (8 * r)) (fun x => |x|) 0 (8 * r) 0 ∧
        (slack R θ y ≤ ε ∨ run l (mesh (8 * r)) (skew θ) 0 (8 * r) y ≤
          run l (mesh (8 * r)) (fun x => |x|) 0 (8 * r) 0 - η) := by
  obtain ⟨θ₁, t1, near⟩ := near_start (R := R) hL hB hε
  obtain ⟨η, η0, far⟩ := skew_strict hL hB t1
  have main : ∀ r > 0, ∀ l, Slow r l L B → ∀ θ, 0 ≤ θ → ∃ y,
      run l (mesh (8 * r)) (skew θ) 0 (8 * r) y ≤ run l (mesh (8 * r)) (fun x => |x|) 0 (8 * r) 0 ∧
        (slack R θ y ≤ ε ∨ run l (mesh (8 * r)) (skew θ) 0 (8 * r) y ≤
          run l (mesh (8 * r)) (fun x => |x|) 0 (8 * r) 0 - η) := fun r hr l h θ hθ => by
    rcases le_total θ θ₁ with c | c
    · obtain ⟨y, a, b⟩ := near r hr l h θ hθ c
      exact ⟨y, a, .inl b⟩
    · obtain ⟨y, a⟩ := far r hr l h θ c
      exact ⟨y, by linarith, .inr a⟩
  refine ⟨η, η0, fun r hr l h θ => ?_⟩
  rcases le_total 0 θ with c | c
  · exact main r hr l h θ c
  · obtain ⟨y, a, b⟩ := main r hr l h (-θ) (by linarith)
    have e : run l (mesh (8 * r)) (skew θ) 0 (8 * r) (-y) =
        run l (mesh (8 * r)) (skew (-θ)) 0 (8 * r) y := by
      rw [skew_mirror θ, run_mirror]
    refine ⟨-y, by rwa [e], ?_⟩
    rw [e, ← slack_mirror, neg_neg]
    exact b

/-- **Converse on a fine grid for any two groups.** -/
theorem skew_rate (h : Best u R) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {X : ℝ}
    (hX : X < u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) ^ 2) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∃ N₀ > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, 0 < p → ∀ n, n = N₀ * p →
      ∀ θ, ∃ ξ, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ n (mesh n)) (P : Finset ℕ) (D : Ω → ℝ), Paced W P u (u ^ 2 / n) D →
        P.card ≤ m + 2 → ∫ ω, skew θ (W.pos n ω + D ω + ξ) ∂μ ≤ total u R - X / m := by
  have R0 : 0 < R 0 := (low_price h.1 h1 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨e₁, he₁, m₀, m00, key⟩ := cells_rate h h1 hγ e hc hX
  obtain ⟨η, η0, st⟩ := starts (R := R) (L := 8 * R 0) (B := R 0) (by positivity) R0.le
    (half_pos he₁)
  set ζ := min (e₁ / 4) (η / 2)
  have ζ0 : 0 < ζ := by positivity
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (|X| / ζ)
  refine ⟨max m₀ m₁, m00.trans_le (le_max_left _ _), fun m hm => ?_⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast m00.trans_le ((le_max_left _ _).trans hm)
  have mX : X / m ≤ ζ := by
    have a : (m₁ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
    rw [div_lt_iff₀ ζ0] at hm₁
    rw [div_le_iff₀ m0]
    nlinarith [le_abs_self X]
  obtain ⟨-, N₀, hN₀, p₀, key⟩ := key m ((le_max_left _ _).trans hm)
  obtain ⟨p₁, hp₁⟩ := exists_nat_gt (u ^ 2 / R 1 / (2 * ζ))
  refine ⟨8 * N₀, by positivity, max p₀ p₁, fun p hp p0 n hn θ => ?_⟩
  obtain ⟨-, key⟩ := key (8 * p) (((le_max_left _ _).trans hp).trans (by omega)) (by omega) n
    (by rw [hn]; ring)
  have r0 : 0 < N₀ * p := by positivity
  have n8 : n = 8 * (N₀ * p) := by rw [hn]; ring
  have n0 : 0 < n := by omega
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have small : u ^ 2 / n / R 1 ≤ 2 * ζ := by
    have a : (p₁ : ℝ) ≤ n := by
      exact_mod_cast ((le_max_right _ _).trans hp).trans (hn ▸ Nat.le_mul_of_pos_left _ (by positivity))
    rw [div_right_comm, div_le_iff₀ n0']
    rw [div_lt_iff₀ (by positivity)] at hp₁
    nlinarith
  obtain ⟨y, y1, y2⟩ := st (N₀ * p) r0 _ (slow_rate h.1 r0) θ
  rw [← n8] at y1 y2
  refine ⟨y + R 1 * Real.sinh θ, fun {Ω} _ {μ} _ W P D hD hP => ?_⟩
  obtain ⟨S, hS, V, v1, v2, loss⟩ := skew_loss h.1 h1 n0 (by positivity) hD θ y
  have E0 := cells_nonneg (u := u) h.1 h1 hD.last fun i => Walk.Gam_mono hS i.le_succ
  have lv := level_le_value h.1.toCone n0
  unfold level at lv
  have z1 : ζ ≤ e₁ / 4 := min_le_left _ _
  have z2 : ζ ≤ η / 2 := min_le_right _ _
  rcases y2 with y2 | y2
  · by_cases hv : value R - W.score R S ≤ e₁
    · linarith [key W P hD.zero hD.last hP S hS hv]
    · linarith [not_le.1 hv]
  · linarith

end GaussianRounds
