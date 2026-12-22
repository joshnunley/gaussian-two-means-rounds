import RoundLead

/-! The converse of the round theorem on a fine grid. A delayed displacement with `m + 2` cuts loses at
least the leading constant over `m`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology Interval

noncomputable section

namespace GaussianRounds

variable {R γ : ℝ → ℝ} {u : ℝ}

/-- Slopes stay bounded before the final time. -/
lemma drop_le (h : Rate R) {s a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hs : s < 1) :
    R a - R b ≤ R 0 / (1 - s) * (b - a) := by
  have s1 : 0 < 1 - s := by linarith
  have R0 : 0 ≤ R 0 := h.toCone.nonneg (left_mem_Icc.2 zero_le_one)
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have mb : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, by linarith⟩
  have c := h.toCone.conc.slope_anti_adjacent (x := a) (y := b) (z := 1)
    ⟨ha, by linarith⟩ (right_mem_Icc.2 zero_le_one) hab (by linarith)
  have b1 : 0 < 1 - b := by linarith
  rw [div_le_div_iff₀ b1 (by linarith)] at c
  have d : R b - R 1 ≤ R 0 := by
    linarith [h.toCone.anti (left_mem_Icc.2 zero_le_one) mb mb.1, h.toCone.last]
  have k : (R a - R b) * (1 - b) ≤ R 0 * (b - a) := by nlinarith
  have d0 : 0 ≤ R a - R b := sub_nonneg.2 (h.toCone.anti ⟨ha, by linarith⟩ mb hab.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ s1]
  nlinarith

/-- Multiples of `q` up to `M * q`, as cuts. -/
def comb (q M : ℕ) : Finset ℕ := (Finset.range (M + 1)).image (· * q)

lemma comb_mem {q M j : ℕ} (h : j ≤ M) : j * q ∈ comb q M :=
  Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))

lemma comb_card (q M : ℕ) : (comb q M).card ≤ M + 1 :=
  Finset.card_image_le.trans (Finset.card_range _).le

/-- With the multiples of `q` among the cuts, cells have length at most `q`. -/
lemma comb_bef {q M : ℕ} {P : Finset ℕ} (hP : ∀ j ≤ M, j * q ∈ P) (q0 : 0 < q) {i : ℕ}
    (hi : i < M * q) : i < bef P i + q := by
  have iq : i / q ≤ M := (Nat.div_lt_of_lt_mul (by rwa [mul_comm])).le
  have a := le_bef (hP _ iq) (Nat.div_mul_le_self i q)
  have b := Nat.lt_div_mul_add q0 (a := i)
  omega

lemma comb_aft {q M J : ℕ} {P : Finset ℕ} (hP : ∀ j ≤ M, j * q ∈ P) (q0 : 0 < q) (hJ : J ≤ M)
    {i : ℕ} (hi : i < J * q) : aft P (M * q) i ≤ J * q ∧ aft P (M * q) i ≤ bef P i + q := by
  have iJ : i / q < J := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have b := Nat.lt_div_mul_add q0 (a := i)
  have a := aft_le (n := M * q) (hi.trans_le (Nat.mul_le_mul_right q hJ))
    (hP (i / q + 1) (by omega)) (by rw [add_mul, one_mul]; exact b)
  have d := le_bef (hP (i / q) (by omega)) (Nat.div_mul_le_self i q)
  have f : (i / q + 1) * q ≤ J * q := Nat.mul_le_mul_right q iJ
  have g : (i / q + 1) * q = i / q * q + q := by rw [add_mul, one_mul]
  exact ⟨a.trans f, by omega⟩

/-- A small parameter that keeps the leading constant. -/
lemma small_param {I X u : ℝ} (I0 : 0 ≤ I) (hX : X < u ^ 2 / 2 * I ^ 2) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    X + t < (1 - t) * (u ^ 2 * max 0 (I - t) ^ 2) / (2 * (1 + 2 * t)) := by
  have c : Tendsto (fun t : ℝ => (1 - t) * (u ^ 2 * max 0 (I - t) ^ 2) / (2 * (1 + 2 * t)) - t)
      (𝓝[>] 0) (𝓝 ((1 - 0) * (u ^ 2 * max 0 (I - 0) ^ 2) / (2 * (1 + 2 * 0)) - 0)) := by
    refine Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
    exact ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) continuousAt_id
  have m : max 0 (I - 0) = I := by rw [sub_zero, max_eq_right I0]
  have v : (1 - 0) * (u ^ 2 * max 0 (I - 0) ^ 2) / (2 * (1 + 2 * 0)) - 0 = u ^ 2 / 2 * I ^ 2 := by
    rw [m]; ring
  rw [v] at c
  obtain ⟨t, a, b⟩ := ((c.eventually (lt_mem_nhds hX)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨t, b.1, b.2, by linarith⟩

/-- An integral over the unit interval is nearly collected before some earlier time. -/
lemma early {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (∫ x in (0 : ℝ)..1, f x) - η ≤ ∫ x in (0 : ℝ)..s, f x := by
  have c := intervalIntegral.continuousOn_primitive_interval' hf
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) 1)
  rw [uIcc_of_le zero_le_one] at c
  have c1 := (c 1 (right_mem_Icc.2 zero_le_one)).mono
    (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ Icc 0 1)
  have ne : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  have ev := c1.eventually (lt_mem_nhds (sub_lt_self (∫ x in (0 : ℝ)..1, f x) hη))
  obtain ⟨s, a, b⟩ := (ev.and self_mem_nhdsWithin).exists
  exact ⟨s, b.1, b.2, a.le⟩

section walk
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {W : Walk μ n (mesh n)} {P : Finset ℕ} {S T : Ω → ℝ}

/-- The lower bound through the number of cells, with the multiples of `q` among the cuts. -/
lemma comb_lower (h : Best u R) (h1 : 0 < R 1) {q M J c : ℕ} (hn : n = M * q) (q0 : 0 < q) (J0 : 0 < J)
    (hJ : J < M) (hP : ∀ j ≤ M, j * q ∈ P) (hc : P.card ≤ c) (hS : W.Sign S) (hT : W.Sign T)
    {s ε θ : ℝ} (s1 : s < 1) (hs : (J : ℝ) / M ≤ s)
    (hε : ∀ k ≤ n, (k : ℝ) / n ≤ s → |W.Gam T k - pay u R ((k : ℝ) / n)| ≤ ε) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) :
    (1 - θ) * (u ^ 2 / n * (∑ i ∈ Finset.range (J * q), 1 / rat R n (bef P i) *
      √(rat R n i - rat R n (i + 1))) ^ 2) ≤ c * (cells u R P n (W.Gam S) +
        R 0 / (1 - s) / M / θ * (4 * μ.real {ω | S ω ≠ T ω}) + 4 * R 0 * ε +
          R 0 * (u ^ 2 / R 1 ^ 2 / n)) := by
  have M0 : 0 < M := by omega
  have n0 : 0 < n := by rw [hn]; positivity
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have M0' : (0 : ℝ) < M := by exact_mod_cast M0
  have R0 : 0 < R 0 := (low_price h.1 h1 (left_mem_Icc.2 zero_le_one)).2
  have Q0 : 0 ≤ R 0 / (1 - s) := div_nonneg R0.le (by linarith)
  have nqR : (n : ℝ) = M * q := by rw [hn]; push_cast; ring
  have q0' : (0 : ℝ) < q := by exact_mod_cast q0
  have kn : J * q < n := by rw [hn]; exact Nat.mul_lt_mul_of_pos_right hJ q0
  have kR : ((J * q : ℕ) : ℝ) / n = J / M := by rw [nqR]; push_cast; field_simp
  have P0 : 0 ∈ P := by simpa using hP 0 (Nat.zero_le _)
  have Pn : n ∈ P := by rw [hn]; exact hP M le_rfl
  have before : ∀ i ≤ J * q, (i : ℝ) / n ≤ s := fun i hi => by
    refine le_trans ?_ (kR.le.trans hs)
    gcongr
  refine cells_lower h h1 n0 P0 Pn (hP J hJ.le) kn.le ((Finset.card_filter_le _ _).trans hc) hS hT
    (fun i hi => ?_) (fun i hi => ?_) (div_nonneg Q0 M0'.le) hθ hθ1
  · have hin : i ≤ n := hi.trans kn.le
    rw [node_of_le hin]; exact hε i hin (before i hi)
  · have c0 := comb_aft hP q0 hJ.le hi
    rw [← hn] at c0
    obtain ⟨c2, c3⟩ := c0
    have c4 := (aft_spec Pn (hi.trans kn)).2
    have c5 := bef_le P i
    unfold rat
    rw [node_of_le (by omega : aft P n i ≤ n), node_of_le (by omega : bef P i ≤ n)]
    refine (drop_le h.1 (by positivity) (by gcongr; omega) (before _ c2) s1).trans ?_
    have c6 : (aft P n i : ℝ) / n - bef P i / n ≤ 1 / M := by
      have : (aft P n i : ℝ) ≤ bef P i + q := by exact_mod_cast c3
      rw [← sub_div, nqR, div_le_div_iff₀ (by positivity) M0']
      nlinarith
    calc _ ≤ R 0 / (1 - s) * (1 / M) := mul_le_mul_of_nonneg_left c6 Q0
      _ = R 0 / (1 - s) / M := by ring

end walk

/-- Sizes that go with a small parameter `t`: the number `M` of grid cells and the last cell `J`. -/
lemma sizes {t s : ℝ} {m : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) (h1 : 4 < t * m)
    (h2 : 8 < (1 - s) * (t * m)) : ∃ M J : ℕ, t * m ≤ M ∧ (M : ℝ) < t * m + 1 ∧ 0 < J ∧ J < M ∧
      s * M + 2 ≤ J ∧ (J : ℝ) / M ≤ (1 + s) / 2 := by
  obtain ⟨M, M1, M2⟩ : ∃ M : ℕ, t * m ≤ M ∧ (M : ℝ) < t * m + 1 :=
    ⟨⌈t * m⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have M0 : (0 : ℝ) < M := by linarith
  have sM := mul_nonneg s0 M0.le
  obtain ⟨J, J1, J2⟩ : ∃ J : ℕ, s * M + 2 ≤ J ∧ (J : ℝ) < s * M + 3 :=
    ⟨⌈s * M + 2⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (a := s * M + 2) (by linarith); linarith⟩
  have big : 8 < (1 - s) * M := h2.trans_le (mul_le_mul_of_nonneg_left M1 (by linarith))
  have JM : (J : ℝ) / M ≤ (1 + s) / 2 := by rw [div_le_iff₀ M0]; linarith
  have J0 : (0 : ℝ) < J := by linarith
  have JM' : (J : ℝ) < M := by
    have : (J : ℝ) / M < 1 := by linarith
    rwa [div_lt_one M0] at this
  exact ⟨M, J, M1, M2, by exact_mod_cast J0, by exact_mod_cast JM', J1, JM⟩

/-- The arithmetic of the leading loss. -/
lemma lead_arith {t m M X B V2 u Q L n c E : ℝ} (t0 : 0 < t) (m0 : 0 < m) (M1 : t * m ≤ M)
    (hc : c ≤ (1 + 2 * t) * m) (hE : E ≤ t ^ 2 / M + t / (4 * m) + L / n) (hB : 0 ≤ B + E)
    (low : (1 - t) * (u ^ 2 * V2) ≤ c * (B + E))
    (ht : X + t < (1 - t) * (u ^ 2 * V2) / (2 * (1 + 2 * t))) (Ln : L / n ≤ t / (8 * m)) (hQ : Q ≤ L / n) :
    X / m ≤ B / 2 - Q / 2 := by
  have M0 : 0 < M := (mul_pos t0 m0).trans_le M1
  have w : 0 < 1 + 2 * t := by linarith
  have low2 := low.trans (mul_le_mul_of_nonneg_right hc hB)
  have fin : (X + t) / m < (B + E) / 2 := by
    rw [div_lt_iff₀ m0]
    refine ht.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := low2
      _ = _ := by ring
  have f1 : t ^ 2 / M ≤ t / m := by
    rw [div_le_div_iff₀ M0 m0]; nlinarith
  have f3 : (X + t) / m = X / m + t / m := add_div _ _ _
  have f4 : t / (4 * m) = t / m / 4 := by field_simp
  have f5 : t / (8 * m) = t / m / 8 := by field_simp
  have f6 : 0 < t / m := by positivity
  linarith

/-- Cuts at multiples of `q` lose nothing in total. -/
lemma cells_nonneg (h : Rate R) (h1 : 0 < R 1) {n : ℕ} {P : Finset ℕ} (hP : n ∈ P) {G : ℕ → ℝ}
    (hG : ∀ i, G i ≤ G (i + 1)) : 0 ≤ cells u R P n G :=
  add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    sub_nonneg.2 (inv_rat h h1 n (bef_le _ i)))) (Finset.sum_nonneg fun i hi =>
      mul_nonneg (sub_nonneg.2 (rat_anti h n (aft_spec hP (Finset.mem_range.1 hi)).2))
        (sub_nonneg.2 (hG i)))

/-- The sum over fine cells collects the integral up to a small parameter. -/
lemma main_sum {I Z t : ℝ} {n : ℕ} (hn : 0 < n) (h : I - t ≤ 1 / √n * Z) :
    max 0 (I - t) ^ 2 ≤ Z ^ 2 / n := by
  have n0' : (0 : ℝ) < n := by exact_mod_cast hn
  have b : (1 / √n * Z) ^ 2 = Z ^ 2 / n := by rw [mul_pow, div_pow, Real.sq_sqrt n0'.le]; ring
  rw [← b]
  rcases le_total (I - t) 0 with g | g
  · rw [max_eq_left g]; simpa using sq_nonneg (1 / √n * Z)
  · rw [max_eq_right g]; exact pow_le_pow_left₀ g h 2

/-- The bound for one grid, with its parameters fixed. -/
lemma core {t m M n B V2 X Z Q μr L c : ℝ} {R0 R1 : ℝ} (hR0 : 0 < R0) (hR1 : 0 < R1) (t0 : 0 < t)
    (t1 : t < 1) (m0 : 0 < m) (tm4 : 4 < t * m) (M1 : t * m ≤ M) (M2 : M < t * m + 1) (n0 : 0 < n)
    (Q0 : 0 < Q) (hB : 0 ≤ B) (mr : 0 ≤ μr) (close : μr ≤ t ^ 3 / (4 * Q))
    (hL : L = R0 * (u ^ 2 / R1 ^ 2) + u ^ 2 / R1) (Ln : L / n ≤ t / (8 * m)) (hc : c = m + M + 3)
    (V : V2 ≤ Z ^ 2 / n) (ht : X + t < (1 - t) * (u ^ 2 * V2) / (2 * (1 + 2 * t)))
    (low : (1 - t) * (u ^ 2 / n * Z ^ 2) ≤ c * (B + Q / M / t * (4 * μr) +
      4 * R0 * (t / (16 * R0 * m)) + R0 * (u ^ 2 / R1 ^ 2 / n))) :
    X / m ≤ B / 2 - u ^ 2 / n / R1 / 2 := by
  have M0 : 0 < M := (mul_pos t0 m0).trans_le M1
  have low1 : (1 - t) * (u ^ 2 * V2) ≤ (1 - t) * (u ^ 2 / n * Z ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc _ ≤ u ^ 2 * (Z ^ 2 / n) := mul_le_mul_of_nonneg_left V (sq_nonneg u)
      _ = _ := by ring
  have c2 : Q / M / t * (4 * μr) ≤ t ^ 2 / M := by
    calc _ ≤ Q / M / t * (4 * (t ^ 3 / (4 * Q))) := by gcongr
      _ = _ := by field_simp
  have c3 : 4 * R0 * (t / (16 * R0 * m)) = t / (4 * m) := by field_simp; ring
  have c4 : R0 * (u ^ 2 / R1 ^ 2 / n) + u ^ 2 / n / R1 = L / n := by rw [hL]; ring
  have p1 : 0 ≤ Q / M / t * (4 * μr) := by positivity
  have p2 : 0 ≤ t / (4 * m) := by positivity
  have p3 : 0 ≤ R0 * (u ^ 2 / R1 ^ 2 / n) := by positivity
  have p4 : 0 ≤ u ^ 2 / n / R1 := by positivity
  rw [c3] at low
  refine lead_arith (E := Q / M / t * (4 * μr) + t / (4 * m) + R0 * (u ^ 2 / R1 ^ 2 / n)) (c := c)
    (V2 := V2) (u := u) (L := L) (n := n) t0 m0 M1 (by rw [hc]; linarith) (by linarith) (by linarith)
    (low1.trans (low.trans (le_of_eq (by ring)))) ht Ln (by linarith)

/-- The number of rounds from which the bound holds. -/
lemma enough {t s τ e₁ X : ℝ} (t0 : 0 < t) (s1 : s < 1) (hτ : 0 < τ) (he₁ : 0 < e₁) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → 0 < (m : ℝ) ∧ 4 < t * m ∧ 1 / (t * m) < τ ∧
      8 < (1 - s) * (t * m) ∧ X / m ≤ e₁ / 2 := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 / t + 1 / (t * τ) + 8 / (t * (1 - s)) + 2 * |X| / e₁)
  have a1 : 0 < 4 / t := by positivity
  have a2 : 0 < 1 / (t * τ) := by positivity
  have a3 : 0 < 8 / (t * (1 - s)) := div_pos (by norm_num) (mul_pos t0 (by linarith))
  have a4 : 0 ≤ 2 * |X| / e₁ := by positivity
  refine ⟨m₀, by have : (0 : ℝ) < m₀ := by linarith
                 exact_mod_cast this, fun m hm => ?_⟩
  have mR : 4 / t + 1 / (t * τ) + 8 / (t * (1 - s)) + 2 * |X| / e₁ < (m : ℝ) :=
    hm₀.trans_le (by exact_mod_cast hm)
  have m0 : (0 : ℝ) < m := by linarith
  refine ⟨m0, ?_, ?_, ?_, ?_⟩
  · have : 4 / t < m := by linarith
    rw [div_lt_iff₀ t0] at this; linarith
  · have : 1 / (t * τ) < m := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    rw [div_lt_iff₀ (by positivity)]; linarith
  · have : 8 / (t * (1 - s)) < m := by linarith
    rw [div_lt_iff₀ (mul_pos t0 (by linarith))] at this; linarith
  · have : 2 * |X| / e₁ < m := by linarith
    rw [div_lt_iff₀ he₁] at this
    rw [div_le_iff₀ m0]; linarith [le_abs_self X]

/-- Grids fine enough for given errors. -/
lemma fine_enough {L t m V e₁ : ℝ} (hL : 0 ≤ L) (t0 : 0 < t) (m0 : 0 < m) (hV : 0 ≤ V) (he₁ : 0 < e₁) :
    ∃ p₀ : ℕ, ∀ n : ℕ, p₀ ≤ n → 0 < n → L / n ≤ t / (8 * m) ∧ V / n ≤ e₁ := by
  obtain ⟨p₀, hp₀⟩ := exists_nat_gt (8 * m * L / t + V / e₁)
  refine ⟨p₀, fun n hn n0 => ?_⟩
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have np : (p₀ : ℝ) ≤ n := by exact_mod_cast hn
  have b1 : 0 ≤ 8 * m * L / t := by positivity
  have b2 : 0 ≤ V / e₁ := by positivity
  constructor
  · have a : 8 * m * L / t < n := by linarith
    rw [div_lt_iff₀ t0] at a
    rw [div_le_div_iff₀ n0' (by positivity)]; linarith
  · have a : V / e₁ < n := by linarith
    rw [div_lt_iff₀ he₁] at a
    rw [div_le_iff₀ n0']; linarith

/-- **Loss of a set of cuts on a fine grid**, for a nearly optimal sign. -/
theorem cells_rate (h : Best u R) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {X : ℝ}
    (hX : X < u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) ^ 2) :
    ∃ e₁ > 0, ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, X / m ≤ e₁ / 2 ∧
      ∃ N₀ > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, 0 < p → ∀ n, n = N₀ * p → u ^ 2 / n / R 1 ≤ e₁ ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (W : Walk μ n (mesh n)) (P : Finset ℕ), 0 ∈ P → n ∈ P → P.card ≤ m + 2 →
          ∀ S, W.Sign S → value R - W.score R S ≤ e₁ →
            X / m ≤ cells u R P n (W.Gam S) / 2 - u ^ 2 / n / R 1 / 2 := by
  have hf := hγ.sqrt.price h.1 h1
  have R0 : 0 < R 0 := (low_price h.1 h1 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨t, t0, t1, ht⟩ := small_param (hf.int_nonneg le_rfl zero_le_one le_rfl) hX
  obtain ⟨s, s0, s1, hs⟩ := early hf.int (half_pos t0)
  obtain ⟨τ, hτ, lead⟩ := lead_sum h.1 h1 hγ e (half_pos t0)
  have s'1 : (1 + s) / 2 < 1 := by linarith
  have Q0 : 0 < R 0 / (1 - (1 + s) / 2) := div_pos R0 (by linarith)
  obtain ⟨e₁, he₁, anc⟩ := anchor h h1 hc
    (ε := t ^ 3 / (4 * (R 0 / (1 - (1 + s) / 2)))) (by positivity)
  obtain ⟨m₀, m00, hm₀⟩ := enough (X := X) t0 s1 hτ he₁
  refine ⟨e₁, he₁, m₀, m00, fun m hm => ⟨(hm₀ m hm).2.2.2.2, ?_⟩⟩
  obtain ⟨m0, tm4, tmτ, tms, -⟩ := hm₀ m hm
  obtain ⟨M, J, M1, M2, J0, JM, J1, Js⟩ := sizes s0 s1 tm4 tms
  have M0' : (0 : ℝ) < M := by linarith
  have M0 : 0 < M := by exact_mod_cast M0'
  obtain ⟨N₀, hN₀, key⟩ := anc (t / (16 * R 0 * m)) (by positivity) ((1 + s) / 2) s'1
  obtain ⟨p₀, hp₀⟩ := fine_enough (L := R 0 * (u ^ 2 / R 1 ^ 2) + u ^ 2 / R 1) (V := u ^ 2 / R 1)
    (by positivity) t0 m0 (by positivity) he₁
  refine ⟨N₀ * M, by positivity, p₀, fun p hp p0 n hn => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = N₀ * p := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have nq : n = M * q := by rw [hn, hq]; ring
  have n0 : 0 < n := by rw [nq]; positivity
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have nqR : (n : ℝ) = M * q := by rw [nq]; push_cast; ring
  obtain ⟨Ln, en⟩ := hp₀ n (by rw [hn]; exact hp.trans (Nat.le_mul_of_pos_left _ (by positivity))) n0
  rw [div_right_comm] at en
  refine ⟨en, fun {Ω} _ {μ} _ W P z0 last hPc S hS hv => ?_⟩
  obtain ⟨T, hT, -, hT1, hT2⟩ := key (M * p) (by positivity) n (by rw [hn]; ring) W
  have dG : ∀ i, W.Gam S i ≤ W.Gam S (i + 1) := fun i => Walk.Gam_mono hS i.le_succ
  have sub : P ⊆ P ∪ comb q M := Finset.subset_union_left
  have ref := cells_refine h.1 h1 sub z0 last (u := u) dG
  have cp : ∀ j ≤ M, j * q ∈ P ∪ comb q M := fun j hj => Finset.mem_union_right _ (comb_mem hj)
  have card : (P ∪ comb q M).card ≤ m + M + 3 := by
    refine (Finset.card_union_le _ _).trans ?_
    have := comb_card q M
    omega
  have P'n : n ∈ P ∪ comb q M := sub last
  generalize P ∪ comb q M = P' at ref cp card P'n
  have E0 := cells_nonneg (u := u) h.1 h1 P'n dG
  have low := comb_lower h h1 nq q0 J0 JM cp card hS hT s'1 Js hT1 t0 t1.le
  have Jq : 0 < J * q := by positivity
  have Jn : J * q < M * q := Nat.mul_lt_mul_of_pos_right JM q0
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have main := lead n n0 (J * q - 1) (by omega) s s0 (by
    rw [Nat.cast_sub Jq, le_div_iff₀ n0', nqR]
    push_cast
    nlinarith) P' (fun i hi => by
      have i1 : i < bef P' i + q := comb_bef cp q0 (by omega)
      have i2 : (i : ℝ) - bef P' i ≤ q := by
        have : (i : ℝ) < bef P' i + q := by exact_mod_cast i1
        linarith
      calc ((i : ℝ) - bef P' i) / n ≤ q / n := by gcongr
        _ = 1 / M := by rw [nqR]; field_simp
        _ ≤ 1 / (t * m) := one_div_le_one_div_of_le (by positivity) M1
        _ < τ := tmτ)
  rw [Nat.sub_add_cancel Jq] at main
  have V := main_sum n0 (Z := ∑ i ∈ Finset.range (J * q), 1 / rat R n (bef P' i) *
    √(rat R n i - rat R n (i + 1))) (I := ∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) (t := t) (by linarith)
  have fin := core (u := u) R0 h1 t0 t1 m0 tm4 M1 M2 n0' Q0 E0 measureReal_nonneg (hT2 S hS hv) rfl Ln
    (c := ((m + M + 3 : ℕ) : ℝ)) (by push_cast; rfl) V ht low
  linarith

/-- **Converse on a fine grid.** -/
theorem paced_rate (h : Best u R) (h1 : 0 < R 1) (hγ : Wedge γ)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, R t = tail (R 1) γ t)
    (hc : ∀ t, 0 ≤ t → t < 1 → Gamma R t = pay u R t) {X : ℝ}
    (hX : X < u ^ 2 / 2 * (∫ t in (0 : ℝ)..1, 1 / R t * √(γ t)) ^ 2) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∃ N₀ > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, 0 < p → ∀ n, n = N₀ * p →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (W : Walk μ n (mesh n)) (P : Finset ℕ) (D : Ω → ℝ), Paced W P u (u ^ 2 / n) D →
        P.card ≤ m + 2 → ∫ ω, |W.pos n ω + D ω| ∂μ ≤ total u R - X / m := by
  obtain ⟨e₁, he₁, m₀, m00, key⟩ := cells_rate h h1 hγ e hc hX
  refine ⟨m₀, m00, fun m hm => ?_⟩
  obtain ⟨mX, N₀, hN₀, p₀, key⟩ := key m hm
  refine ⟨N₀, hN₀, p₀, fun p hp p0 n hn Ω _ μ _ W P D hD hPc => ?_⟩
  obtain ⟨en, key⟩ := key p hp p0 n hn
  have n0 : 0 < n := by rw [hn]; positivity
  obtain ⟨S, hS, loss⟩ := paced_loss h.1 h1 n0 (by positivity) hD
  have E0 := cells_nonneg (u := u) h.1 h1 hD.last fun i => Walk.Gam_mono hS i.le_succ
  by_cases hv : value R - W.score R S ≤ e₁
  · linarith [key W P hD.zero hD.last hPc S hS hv, score_le_value h.1.toCone n0 W hS]
  · linarith [not_le.1 hv]

end GaussianRounds

#print axioms GaussianRounds.paced_rate
