import RoundStrict

/-! Unequal groups lose a fixed amount in the recursion, uniformly over grids. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0}

lemma tanh_le {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
  have a1 := Real.sinh_sub a b
  have a2 : Real.sinh (a - b) ≤ 0 := Real.sinh_nonpos_iff.2 (by linarith)
  linarith

lemma hit_sign (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) (k n : ℕ) (z : ℝ) :
    pull l d (fun y => |y|) sgn k (n + 1) z =
      hit l d k (n + 1) z - hit l d k (n + 1) (-z) := by
  have gs : Grow sgn := .bdd nice_abs.mono.measurable (C := 1) nice_abs.bdd
  have go : Grow fun y : ℝ => if y = 0 then (1 : ℝ) else 0 := .bdd (Measurable.ite
    (measurableSet_singleton 0) measurable_const measurable_const) (C := 1) fun y => by
      split_ifs <;> simp
  have c1 := pull_comb hl hd lip_abs.short side_grow one_grow 2 (-1) (n + 1) k z
  have c2 := pull_comb hl hd lip_abs.short gs go 1 (-2) (n + 1) k z
  have e : (fun y => 2 * side y + -1 * (1 : ℝ)) =
      fun y => 1 * sgn y + -2 * (if y = 0 then (1 : ℝ) else 0) := by
    ext y; simp only [side, sgn]
    rcases lt_trichotomy y 0 with h | h | h
    · simp [h.not_gt, h.ne, h.not_ge]
    · simp [h]; norm_num
    · simp [h, h.ne', h.le]; norm_num
  rw [e, c2, pull_const hl lip_abs.short, pull_point hd] at c1
  have := hit_flip hl hd k n z
  unfold hit at *
  linarith

/-- The derivative in the parameter at a minimum, in terms of the averages on the positive side. -/
theorem turned_eq (hl : ∀ k, 0 ≤ l k) (hd : ∀ k, d k ≠ 0) {θ x : ℝ} (n k : ℕ)
    (hm : ∀ y, run l d (skew θ) k (n + 1) x ≤ run l d (skew θ) k (n + 1) y) :
    ∃ z, z = x - Real.sinh θ * ∑ i ∈ Finset.Ico k (k + (n + 1)), l i * d i ∧
      Real.cosh θ * (hit (fun i => l i * Real.cosh θ) d k (n + 1) z -
        hit (fun i => l i * Real.cosh θ) d k (n + 1) (-z)) = Real.sinh θ ∧
      pull l d (skew θ) (turned θ) k (n + 1) x =
        -(hit (fun i => l i * Real.cosh θ) d k (n + 1) z * Real.exp (-θ) *
          (mean (fun i => l i * Real.cosh θ) d k (n + 1) z -
            mean (fun i => l i * Real.cosh θ) d k (n + 1) (-z))) := by
  have cp := Real.cosh_pos θ
  set l' : ℕ → ℝ := fun i => l i * Real.cosh θ
  have hl' : ∀ k, 0 ≤ l' k := fun k => mul_nonneg (hl k) cp.le
  have hf : Short fun y : ℝ => Real.cosh θ * |y| := by
    refine ⟨Real.cosh θ, cp.le, fun x y => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos cp]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) cp.le
  set z := x - Real.sinh θ * ∑ i ∈ Finset.Ico k (k + (n + 1)), l i * d i with hz
  have sl : ∀ φ, pull l d (skew θ) φ k (n + 1) x = pull l' d (fun y => |y|) φ k (n + 1) z :=
    fun φ => ((run_slide hl hf φ (Real.sinh θ) (n + 1) k).2 x).trans
      (congrFun (run_scale cp.ne' (fun y => |y|) φ (n + 1) k).2 z)
  have gs : Grow sgn := .bdd nice_abs.mono.measurable (C := 1) nice_abs.bdd
  have sum := hit_flip hl' hd k n z
  have st : Real.cosh θ * (hit l' d k (n + 1) z - hit l' d k (n + 1) (-z)) = Real.sinh θ := by
    have a := (IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hm) (skew_slope hl hd θ k n x))
    rw [sl, pull_comb hl' hd lip_abs.short gs one_grow, pull_const hl' lip_abs.short,
      hit_sign hl' hd] at a
    linarith
  refine ⟨z, rfl, st, ?_⟩
  have gQ : Grow fun y => plus (-y) := by
    obtain ⟨m, C, h0, h⟩ := plus_grow
    exact ⟨m.comp measurable_neg, C, h0, fun y => by simpa using h (-y)⟩
  have fl : pull l' d (fun y => |y|) (fun y => plus (-y)) k (n + 1) z = gone l' d k (n + 1) (-z) :=
    (pull_flip (fun y => abs_neg y) (n + 1) k z).symm
  have tn : pull l' d (fun y => |y|) (turned θ) k (n + 1) z =
      (Real.sinh θ - Real.cosh θ) * gone l' d k (n + 1) z +
        (Real.sinh θ + Real.cosh θ) * gone l' d k (n + 1) (-z) := by
    have e : turned θ = fun y => (Real.sinh θ - Real.cosh θ) * plus y +
        (Real.sinh θ + Real.cosh θ) * plus (-y) := by
      ext y; simp only [turned, plus]
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    rw [e, pull_comb hl' hd lip_abs.short plus_grow gQ, fl]; rfl
  have p1 := hit_pos hl' hd k n z
  have p2 := hit_pos hl' hd k n (-z)
  have g1 : gone l' d k (n + 1) z = mean l' d k (n + 1) z * hit l' d k (n + 1) z :=
    (div_mul_cancel₀ _ p1.ne').symm
  have g2 : gone l' d k (n + 1) (-z) = mean l' d k (n + 1) (-z) * hit l' d k (n + 1) (-z) :=
    (div_mul_cancel₀ _ p2.ne').symm
  have w : hit l' d k (n + 1) z * (Real.cosh θ - Real.sinh θ) =
      hit l' d k (n + 1) (-z) * (Real.cosh θ + Real.sinh θ) := by
    linear_combination st - Real.sinh θ * sum
  rw [sl, tn, g1, g2, ← Real.cosh_sub_sinh]
  linear_combination -(mean l' d k (n + 1) (-z)) * w

lemma Slow.scale {r : ℕ} {L B c D : ℝ} (h : Slow r l L B) (hc : 0 ≤ c) (hD : c ≤ D) (hL : 0 ≤ L) :
    Slow r (fun i => l i * c) (L * D) (B * D) where
  nonneg k := mul_nonneg (h.nonneg k) hc
  mono i j hij hj := mul_le_mul_of_nonneg_right (h.mono i j hij hj) hc
  le i hi := mul_le_mul (h.le i hi) hD hc hL
  sum := by
    have e : ∑ i ∈ Finset.range (8 * r), l i * c * (mesh (8 * r) i : ℝ) =
        (∑ i ∈ Finset.range (8 * r), l i * (mesh (8 * r) i : ℝ)) * c := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have p : 0 ≤ ∑ i ∈ Finset.range (8 * r), l i * (mesh (8 * r) i : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (mesh (8 * r) i).2
    rw [e]
    exact mul_le_mul h.sum hD hc (p.trans h.sum)

/-- Starting points with unequal chances of the two sides are away from the origin. -/
lemma Slow.away {r : ℕ} {L B : ℝ} (h : Slow r l L B) (hr : 0 < r) (hL : 0 ≤ L) {z : ℝ} (hz : 0 ≤ z) :
    hit l (mesh (8 * r)) 0 (8 * r) z - hit l (mesh (8 * r)) 0 (8 * r) (-z) ≤
      (L + 1 / √(1 / 8)) * z := by
  have hd := mesh_ne (N := 8 * r) (by omega)
  obtain ⟨N, hN⟩ : ∃ N, 8 * r = N + 1 := ⟨8 * r - 1, by omega⟩
  obtain ⟨s, c, hF, hc⟩ := h.fine hr hL (by omega : 0 < 6 * r)
  have e : ∀ x, s x = hit l (mesh (8 * r)) 0 (8 * r) x - hit l (mesh (8 * r)) 0 (8 * r) (-x) := by
    intro x
    generalize mesh (8 * r) = d at hd hF
    rw [hN] at hF ⊢
    rw [← hit_sign h.nonneg hd]
    have a := skew_slope h.nonneg hd 0 0 N x
    rw [skew_zero] at a
    have b := a.unique (hF.ders x)
    rw [← b]
    congr 1; ext y; simp
  have a := image_sub_le_mul_sub_of_deriv_le (fun y => (hF.derc y).differentiableAt)
    (fun y => by rw [(hF.derc y).deriv]; exact hc y) hz
  rw [e, e] at a
  simpa using a

/-- **Unequal groups lose a fixed amount.** -/
theorem skew_strict {L B θ₁ : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hθ₁ : 0 < θ₁) :
    ∃ η > 0, ∀ r > 0, ∀ l, Slow r l L B → ∀ θ ≥ θ₁, ∃ x,
      run l (mesh (8 * r)) (skew θ) 0 (8 * r) x ≤
        run l (mesh (8 * r)) (fun x => |x|) 0 (8 * r) 0 - η := by
  set D := Real.cosh θ₁
  have D0 : 0 < D := Real.cosh_pos _
  set Q := L * D + 1 / √(1 / 8) with hQ
  have Q0 : 0 < Q := by positivity
  set t := Real.tanh (θ₁ / 2)
  have t0 : 0 < t := by
    simp only [t]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
  obtain ⟨c, c0, hc⟩ := apart (L := L * D) (B := B * D) (z := t / Q) (by positivity) (by positivity)
    (by positivity)
  set κ := 1 / 2 * Real.exp (-θ₁) * c
  have κ0 : 0 < κ := by positivity
  refine ⟨κ * (θ₁ / 2), by positivity, fun r hr l h θ hθ => ?_⟩
  have hl := h.nonneg
  have hd := mesh_ne (N := 8 * r) (by omega)
  have sep := hc r hr
  have away := fun (l' : ℕ → ℝ) (h' : Slow r l' (L * D) (B * D)) (z : ℝ) (hz : 0 ≤ z) =>
    h'.away hr (by positivity : 0 ≤ L * D) hz
  obtain ⟨N, hN⟩ : ∃ N, 8 * r = N + 1 := ⟨8 * r - 1, by omega⟩
  have sc : ∀ c, 0 ≤ c → c ≤ D → Slow r (fun i => l i * c) (L * D) (B * D) := fun c h1 h2 =>
    h.scale h1 h2 hL
  generalize mesh (8 * r) = d at *
  rw [hN] at *
  obtain ⟨x₁, h1⟩ := skew_min (l := l) (d := d) hl hd N 0 (by positivity : 0 ≤ θ₁ / 2)
  obtain ⟨x₂, -, h2⟩ := skew_drop (l := l) (d := d) hl hd N 0 (κ := κ) (by positivity : 0 ≤ θ₁ / 2)
    (by linarith : θ₁ / 2 ≤ θ₁) fun s hs x hx _ => by
      obtain ⟨z, -, e1, e2⟩ := turned_eq hl hd N 0 hx
      have s0 : 0 < s := by linarith [hs.1]
      have cs : Real.cosh s ≤ D := Real.cosh_le_cosh.2 (by
        rw [abs_of_pos s0, abs_of_pos hθ₁]; exact hs.2.le)
      have cp := Real.cosh_pos s
      have sl := sc _ cp.le cs
      set l' : ℕ → ℝ := fun i => l i * Real.cosh s
      have hl' := sl.nonneg
      have ts : t ≤ hit l' d 0 (N + 1) z - hit l' d 0 (N + 1) (-z) := by
        have : hit l' d 0 (N + 1) z - hit l' d 0 (N + 1) (-z) = Real.tanh s := by
          rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff cp.ne']; linarith
        rw [this]
        exact tanh_le hs.1
      have mh := hit_mono hl' hd 0 (N + 1)
      have z0 : 0 ≤ z := by
        by_contra hn
        have := mh (by linarith [not_le.1 hn] : z ≤ -z)
        linarith
      have zl : t / Q ≤ z := by
        rw [div_le_iff₀ Q0]
        have := away l' sl z z0
        linarith
      have m := mean_mono hl' hd 0 N
      have g1 := m zl
      have g2 := m (neg_le_neg zl)
      have g3 := sep l' sl
      have g4 : c ≤ mean l' d 0 (N + 1) z - mean l' d 0 (N + 1) (-z) := by linarith
      have hh := hit_half hl' hd 0 N z0
      rw [e2]
      refine neg_le_neg ?_
      have ex : Real.exp (-θ₁) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith [hs.2])
      simp only [κ]
      gcongr
  obtain ⟨x₃, -, h3⟩ := skew_drop (l := l) (d := d) hl hd N 0 (κ := 0) hθ₁.le hθ fun s hs x hx h0 => by
    rw [neg_zero]; exact turned_nonpos hl hd (hθ₁.le.trans hs.1) N 0 hx h0
  refine ⟨x₃, ?_⟩
  have h4 := h3 x₂
  have h5 := h2 x₁
  linarith

end GaussianRounds
