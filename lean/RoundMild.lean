import RoundEuler

/-! The value function `v` solves the equation `v_t + (v_xx + γ v_x²) / 2 = 0`, `v (1, x) = |x|`, in
its integrated form: `v (s, ·)` is the average of `v (t, ·)` over a Gaussian of variance `t - s`, plus
one half of the integral of `γ` times the averages of `v_x²` in between. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {β γ : ℝ → ℝ}

lemma heat_bdd {F : ℝ → ℝ} (h : Mild F) {A : ℝ} (hb : ∀ x, |F x| ≤ A) (d : ℝ≥0) (x : ℝ) :
    |heat d F x| ≤ A := by
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (h.int_shift d x).abs (integrable_const A) fun z => hb _).trans ?_
  simp

/-- Averages over slightly different times are close. -/
lemma heat_delay {g : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hg : Lip C g) (a b : ℝ≥0) (x : ℝ) :
    |heat a g x - heat b g x| ≤ C * √|(a : ℝ) - b| := by
  have key : ∀ a b : ℝ≥0, a ≤ b → |heat a g x - heat b g x| ≤ C * √|(a : ℝ) - b| := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have e : heat b g x = heat a (heat (b - a) g) x := by
      rw [heat_heat hg.short.mild, add_tsub_cancel_of_le hab]
    have m := (heat_lip hg (b - a)).short.mild
    rw [e, ← heat_sub hg.short.mild m]
    refine heat_bdd (hg.short.mild.sub m) (fun y => ?_) a x
    have := heat_near' hC hg (b - a) y
    rwa [abs_sub_comm, abs_sub_comm (a : ℝ), abs_of_nonneg (sub_nonneg.2 hab'), ← NNReal.coe_sub hab]
  rcases le_total a b with q | q
  · exact key a b q
  · rw [abs_sub_comm, abs_sub_comm (a : ℝ)]; exact key b a q

/-- One step of the recursion, up to a small error. -/
lemma step_square {f s c : ℝ → ℝ} (h : Fine f s c) {l L C : ℝ} {d : ℝ≥0} (hl : 0 ≤ l) (hL : l ≤ L)
    (hd : d ≤ 1) (hC : ∀ x, c x ≤ C) (x : ℝ) {D : ℝ} (hD : |D| ≤ 1) :
    |back l d f x - heat d f x - l * d / 2 * D ^ 2| ≤
      toll L C * (d * √d) + C * (l * d) ^ 2 + l * d * |heat d s x - D| := by
  have ms : Mild s := .bdd h.mono.measurable h.bdd
  set r := heat d s x with hr
  have r1 : |r| ≤ 1 := heat_bdd ms h.bdd d x
  have C0 : 0 ≤ C := (h.c0 0).trans (hC 0)
  have w0 : 0 ≤ l * (d : ℝ) := mul_nonneg hl d.2
  have up := feed_loss hl hL hd h hC x
  have lo := steer_le h.short hl d x r
  rw [← hr] at up
  set w := l * (d : ℝ) * r with hw
  have w2 : w ^ 2 ≤ (l * d) ^ 2 := by
    rw [hw, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 r1)
  have t : |heat d f (x + w) - heat d f x - w * r| ≤ C * w ^ 2 := by
    have mf := h.short.mild
    have m1 : Mild fun y => f (y + w) := by simpa only [add_comm] using mf.shift w
    have e : heat d f (x + w) - heat d f x - w * r =
        heat d (fun y => f (y + w) - f y - w * s y) x := by
      rw [heat_sub (m1.sub mf) ((Mild.const w).mul ms), heat_sub m1 mf, heat_smul]
      congr 2
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring_nf)
    rw [e]
    exact heat_bdd ((m1.sub mf).sub ((Mild.const w).mul ms)) (fun y => h.taylor hC y w) d x
  have t' := abs_le.1 t
  have cw := mul_le_mul_of_nonneg_left w2 C0
  have sq : |r ^ 2 - D ^ 2| ≤ 2 * |r - D| := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have sq' : |l * d / 2 * (r ^ 2 - D ^ 2)| ≤ l * d * |r - D| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc l * d / 2 * |r ^ 2 - D ^ 2| ≤ l * d / 2 * (2 * |r - D|) := by gcongr
      _ = _ := by ring
  have s' := abs_le.1 sq'
  have wr : w * r = l * d * r ^ 2 := by rw [hw]; ring
  have T0 : 0 ≤ toll L C * (d * √d) := by
    have := hl.trans hL
    have := room_nonneg L
    unfold toll; positivity
  rw [wr] at t'
  rw [abs_le]
  constructor <;> nlinarith [t'.1, t'.2, s'.1, s'.2]

lemma wave_step (β : ℝ → ℝ) {T k : ℕ} (hk : k < T) :
    wave β T k = back (slope β T k) (mesh T 0) (wave β T (k + 1)) := by
  rw [wave, show T - k = (T - (k + 1)) + 1 by omega, run_succ]; rfl

lemma wave_lip (h : Cone β) {T : ℕ} (hT : 0 < T) (k : ℕ) : Lip 1 (wave β T k) :=
  (run_nice (slope_nonneg h T) (mesh_ne hT) nice_abs (T - k) k).lip

lemma front_lip (h : Cone β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Lip 1 (front β t) := fun x y => by
  refine le_of_tendsto (((front_lim h ht x).sub (front_lim h ht y)).abs) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT using wave_lip h hT _ x y

lemma grid_le {a b T : ℕ} (hab : a ≤ b) : (a : ℝ) / T ≤ b / T :=
  div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg _)

/-- Summation of the steps. -/
lemma duhamel {F : ℕ → ℝ → ℝ} (hF : ∀ k, Lip 1 (F k)) {G : ℝ → ℝ} (hG : Mild G) {a e : ℕ → ℝ} {d : ℝ≥0}
    (i n : ℕ) (H : ∀ k < n, ∀ x, |F (i + k) x - heat d (F (i + k + 1)) x - a k * G x| ≤ e k) (x : ℝ) :
    |F i x - heat (n * d) (F (i + n)) x - ∑ k ∈ Finset.range n, a k * heat (k * d) G x| ≤
      ∑ k ∈ Finset.range n, e k := by
  induction n with
  | zero => simp [heat, gau, gaussianReal_zero_var]
  | succ n ih =>
    have ih := ih fun k hk => H k (by omega)
    have m0 := (hF (i + n)).short.mild
    have m1 := (hF (i + n + 1)).short.mild
    have m2 := (heat_lip (hF (i + n + 1)) d).short.mild
    have m3 := (Mild.const (a n)).mul hG
    have s := heat_bdd ((m0.sub m2).sub m3) (H n (by omega)) (n * d) x
    rw [heat_sub (m0.sub m2) m3, heat_sub m0 m2, heat_heat m1, heat_smul] at s
    rw [Finset.sum_range_succ, Finset.sum_range_succ, show ((n + 1 : ℕ) : ℝ≥0) * d = n * d + d by
      push_cast; ring, ← add_assoc]
    have p := abs_le.1 ih
    have q := abs_le.1 s
    rw [abs_le]
    constructor <;> linarith [p.1, p.2, q.1, q.2]

/-- The squared slope of the value function. -/
def beam (β : ℝ → ℝ) (t x : ℝ) : ℝ := drift β t x ^ 2

lemma beam_le (h : Cone β) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : ℝ) : |beam β t x| ≤ 1 := by
  rw [beam, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_one_iff_abs_le_one _).2 (drift_abs h ht x)

lemma beam_mild (h : Cone β) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : Mild (beam β t) :=
  .bdd ((drift_mono h ht).measurable.pow_const 2) (beam_le h ht)

lemma square_gap {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) : |p ^ 2 - q ^ 2| ≤ 2 * |p - q| := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)

lemma beam_lip (h : Cone β) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 - δ)) :
    Lip (2 * bound β δ) (beam β t) := fun x y => by
  have t1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have := square_gap (drift_abs h t1 x) (drift_abs h t1 y)
  have a := drift_lip h hδ ht x y
  rw [beam, beam]; linarith

/-- The steps of the recursion over a short block. -/
lemma block_grid (h : Cone β) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) : ∃ ρ > 0, ∃ Q : ℝ, ∃ T0 : ℕ, 0 < T0 ∧
    ∀ T ≥ T0, ∀ i n : ℕ, ((i + n : ℕ) : ℝ) / T ≤ 1 - δ → (n : ℝ) / T ≤ ρ →
      ∀ t ∈ Icc (0 : ℝ) (1 - δ), (∀ k < n, |((i + k : ℕ) : ℝ) / T - t| ≤ ρ) → ∀ x,
        |wave β T i x - heat (n * mesh T 0) (wave β T (i + n)) x -
          (β (node T i) - β (node T (i + n))) / 2 * beam β t x| ≤
            Q * √(1 / T) + κ * (β (node T i) - β (node T (i + n))) := by
  have C0 := bound_pos h hδ
  set C := bound β δ with hCd
  set L := β 0 / δ with hL
  have b0 := h.nonneg (left_mem_Icc.2 zero_le_one)
  have L0 : 0 ≤ L := by positivity
  have R0 := room_nonneg L
  set κ' := κ / 4 with hκ'
  have κ0 : 0 < κ' := by positivity
  obtain ⟨K1, hK1, gu⟩ := guide_near h hδ κ0
  obtain ⟨ρ, ρ0, tm⟩ := drift_time h hδ κ0
  obtain ⟨K2, hK2, sm⟩ := small_step (show 0 < min 1 (δ / 4) by positivity)
  set Q := toll L C + C * L ^ 2 with hQ
  have T00 : 0 ≤ toll L C := by unfold toll; positivity
  have Q0 : 0 ≤ Q := by positivity
  refine ⟨min ρ ((κ' / C) ^ 2), by positivity, Q, max K1 K2, lt_of_lt_of_le hK1 (le_max_left _ _),
    fun T hT i n hin hn t ht near x => ?_⟩
  have T1 := (le_max_left _ _).trans hT
  have T2 := (le_max_right _ _).trans hT
  have hT0 : 0 < T := lt_of_lt_of_le hK1 T1
  have T' : (0 : ℝ) < T := by exact_mod_cast hT0
  have st := sm T T2
  have d1 : (1 : ℝ) / T ≤ 1 := st.trans (min_le_left _ _)
  have d4 : 4 / δ ≤ T := by
    have := st.trans (min_le_right _ _)
    rw [div_le_iff₀ T'] at this
    rw [div_le_iff₀ hδ]; linarith
  have t1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  set d := mesh T 0 with hd
  have dc : (d : ℝ) = 1 / T := mesh_coe T 0
  have hd1 : d ≤ 1 := by rw [← NNReal.coe_le_coe, dc]; exact d1
  have iT : i + n ≤ T := by
    rw [div_le_iff₀ T'] at hin
    have : ((i + n : ℕ) : ℝ) ≤ T := by nlinarith
    exact_mod_cast this
  set g : ℕ → ℝ := fun k => β (node T (i + k)) - β (node T (i + k + 1)) with hg
  have g0 : ∀ k, 0 ≤ g k := fun k => sub_nonneg.2 (h.anti (node_mem _ _) (node_mem _ _)
    (node_mono T (i + k).le_succ))
  have gs : ∀ k, slope β T (i + k) * d = g k := fun k => by rw [dc]; exact slope_div hT0 _
  have low : ∀ k < n, ((i + k + 1 : ℕ) : ℝ) / T ≤ 1 - δ := fun k hk => by
    exact (grid_le (by omega)).trans hin
  have one : ∀ k < n, ∀ x, |wave β T (i + k) x - heat d (wave β T (i + k + 1)) x -
      g k / 2 * beam β t x| ≤ Q * (1 / T * √(1 / T)) + g k * (3 * κ') := fun k hk x => by
    have lk := low k hk
    obtain ⟨c, hc, hcC⟩ := ripple_fine h hδ one_pos d4 (K := T) (M := 1) (j := i + k + 1)
      (by rwa [mul_one])
    rw [ripple_one h] at hc
    have a := gu T T1 1 one_pos (i + k) (by rwa [mul_one]) x
    simp only [mul_one] at a
    have b := tm (node T (i + k)) (by
      rw [node_of_le (by omega)]
      exact ⟨by positivity, (grid_le (by omega)).trans lk⟩) t ht (by
      rw [node_of_le (by omega)]; exact (near k hk).trans (min_le_left _ _)) x
    have ab : |heat d (swell β T 1 (i + k + 1)) x - drift β t x| ≤ 3 * κ' := by
      have a' := abs_le.1 a
      have b' := abs_le.1 b
      have e : mesh T (i + k) = d := rfl
      rw [e] at a'
      rw [abs_le]; constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]
    have s := step_square hc (slope_nonneg h T (i + k)) (slope_late h hT0 hδ lk) hd1 hcC x
      (drift_abs h t1 x)
    rw [← wave_step β (by omega : i + k < T), gs k] at s
    refine s.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ab (g0 k)))
    have q1 : (g k) ^ 2 ≤ L ^ 2 * (1 / T * √(1 / T)) := by
      rw [← gs k, mul_pow, dc]
      have u1 := pow_le_pow_left₀ (slope_nonneg h T (i + k)) (slope_late h hT0 hδ lk) 2
      have u2 : (1 / (T : ℝ)) ^ 2 ≤ 1 / T * √(1 / T) := by
        rw [pow_two]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)
        rw [pow_two]; exact mul_le_of_le_one_right (by positivity) d1
      exact mul_le_mul u1 u2 (by positivity) (by positivity)
    rw [dc, hQ, add_mul, mul_assoc C]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left q1 C0.le)
  have du := duhamel (wave_lip h hT0) (beam_mild h t1) i n one x
  have sg : ∑ k ∈ Finset.range n, g k = β (node T i) - β (node T (i + n)) := by
    have := Finset.sum_range_sub' (fun k => β (node T (i + k))) n
    simpa only [add_zero, ← add_assoc] using this
  have nT : (n : ℝ) / T ≤ 1 := by
    rw [div_le_one T']; exact_mod_cast (by omega : n ≤ T)
  have s1 : ∑ k ∈ Finset.range n, (Q * (1 / T * √(1 / T)) + g k * (3 * κ')) ≤
      Q * √(1 / T) + (β (node T i) - β (node T (i + n))) * (3 * κ') := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul (f := g), sg, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    refine add_le_add ?_ le_rfl
    calc (n : ℝ) * (Q * (1 / T * √(1 / T))) = n / T * (Q * √(1 / T)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) nT
  have s2 : |∑ k ∈ Finset.range n, g k / 2 * heat (k * d) (beam β t) x -
      (β (node T i) - β (node T (i + n))) / 2 * beam β t x| ≤
        (β (node T i) - β (node T (i + n))) * κ' := by
    rw [← sg, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have kn := Finset.mem_range.1 hk
    have := heat_near' (by positivity : 0 < 2 * C) (beam_lip h hδ ht) (k * d) x
    have r : √((k * d : ℝ≥0) : ℝ) ≤ κ' / C := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [NNReal.coe_mul, dc, NNReal.coe_natCast, mul_one_div]
      exact (grid_le kn.le).trans (hn.trans (min_le_right _ _))
    have r2 : 2 * C * √((k * d : ℝ≥0) : ℝ) ≤ 2 * κ' := by
      calc 2 * C * √((k * d : ℝ≥0) : ℝ) ≤ 2 * C * (κ' / C) := by gcongr
        _ = 2 * κ' := by field_simp
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [g0 k])]
    calc g k / 2 * _ ≤ g k / 2 * (2 * κ') := by
          exact mul_le_mul_of_nonneg_left (this.trans r2) (by linarith [g0 k])
      _ = _ := by ring
  have p := abs_le.1 (du.trans s1)
  have q := abs_le.1 s2
  have eκ : κ = 4 * κ' := by rw [hκ']; ring
  rw [eκ, abs_le]
  constructor <;> linarith [p.1, p.2, q.1, q.2]

/-- The value function over a short interval. -/
lemma front_block (h : Cone β) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) : ∃ ρ > 0, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    b ≤ 1 - δ → b - a ≤ ρ → ∀ x, |front β a x - heat (b - a).toNNReal (front β b) x -
      (β a - β b) / 2 * beam β a x| ≤ κ * (β a - β b) := by
  obtain ⟨ρ, ρ0, Q, T0, hT0, H⟩ := block_grid h hδ hκ
  obtain ⟨T1, hT1, sm⟩ := small_step (show 0 < ρ / 4 by positivity)
  refine ⟨ρ / 2, by positivity, fun a b ha hab hb hρ x => ?_⟩
  have am : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have bm : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, by linarith⟩
  have inv : Tendsto (fun T : ℕ => (1 : ℝ) / T) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- grid points converge
  have nodes : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun T : ℕ => (⌊t * T⌋₊ : ℝ) / T) atTop (𝓝 t) := by
    intro t ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ inv
    filter_upwards [eventually_gt_atTop 0] with T hT using (floor_near ht hT).2
  have price : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun T : ℕ => β (node T ⌊t * T⌋₊)) atTop (𝓝 (β t)) := by
    intro t ht
    refine (h.cont t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun T =>
      node_mem _ _⟩)
    refine (nodes t ht).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT using (node_of_le (floor_near ht hT).1).symm
  have le : ∀ T : ℕ, ⌊a * T⌋₊ ≤ ⌊b * T⌋₊ := fun T =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))
  have gap : Tendsto (fun T : ℕ => (((⌊b * T⌋₊ - ⌊a * T⌋₊ : ℕ) : ℝ≥0) * mesh T 0 : ℝ≥0)) atTop
      (𝓝 (b - a).toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal _ (sub_nonneg.2 hab)]
    refine ((nodes b bm).sub (nodes a am)).congr fun T => ?_
    rw [NNReal.coe_mul, mesh_coe, NNReal.coe_natCast, Nat.cast_sub (le T)]; ring
  have mid : Tendsto (fun T : ℕ => heat ((⌊b * T⌋₊ - ⌊a * T⌋₊ : ℕ) * mesh T 0) (wave β T ⌊b * T⌋₊) x)
      atTop (𝓝 (heat (b - a).toNNReal (front β b) x)) := by
    have lf := front_lip h bm
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T2, hT2, η, η0, W⟩ := wave_front h (show 0 < ε / 3 by positivity)
    obtain ⟨T3, hT3, sm'⟩ := small_step η0
    have g2 := (NNReal.tendsto_coe.2 gap).sub_const (((b - a).toNNReal : ℝ≥0) : ℝ)
    rw [sub_self] at g2
    have g3 := (Real.continuous_sqrt.tendsto _).comp g2.abs
    rw [abs_zero, Real.sqrt_zero] at g3
    obtain ⟨T4, hT4⟩ := eventually_atTop.1 (g3.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
    refine ⟨max (max T2 T3) T4, fun T hT => ?_⟩
    have c1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
    have c2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
    have c3 := (le_max_right _ _).trans hT
    have T0' : 0 < T := lt_of_lt_of_le hT2 c1
    have fl := floor_near bm T0'
    have near := fun y => W T c1 _ fl.1 b bm (fl.2.trans (sm' T c2)) y
    have mw := (wave_lip h T0' ⌊b * T⌋₊).short.mild
    have mf := lf.short.mild
    have a1 := heat_bdd (mw.sub mf) near ((⌊b * T⌋₊ - ⌊a * T⌋₊ : ℕ) * mesh T 0) x
    rw [heat_sub mw mf] at a1
    have a2 := heat_delay one_pos lf ((⌊b * T⌋₊ - ⌊a * T⌋₊ : ℕ) * mesh T 0) (b - a).toNNReal x
    have a3 := hT4 T c3
    simp only [Function.comp_apply] at a3
    rw [one_mul] at a2
    rw [Real.dist_eq]
    refine (abs_sub_le _ _ _).trans_lt ((add_le_add a1 a2).trans_lt ?_)
    linarith
  have lhs := ((((front_lim h am x).sub mid).sub
    ((((price a am).sub (price b bm)).div_const 2).mul_const (beam β a x))).abs)
  have rhs : Tendsto (fun T : ℕ => Q * √(1 / T) + κ * (β (node T ⌊a * T⌋₊) - β (node T ⌊b * T⌋₊))) atTop
      (𝓝 (Q * √0 + κ * (β a - β b))) :=
    (((Real.continuous_sqrt.tendsto _).comp inv).const_mul Q).add
      (((price a am).sub (price b bm)).const_mul κ)
  rw [Real.sqrt_zero, mul_zero, zero_add] at rhs
  refine le_of_tendsto_of_tendsto lhs rhs ?_
  filter_upwards [eventually_ge_atTop (max T0 T1)] with T hT
  have c1 := (le_max_left _ _).trans hT
  have c2 := (le_max_right _ _).trans hT
  have T0' : 0 < T := lt_of_lt_of_le hT0 c1
  have T' : (0 : ℝ) < T := by exact_mod_cast T0'
  have st := sm T c2
  have fa := abs_le.1 (floor_near am T0').2
  have fb := abs_le.1 (floor_near bm T0').2
  have eq : ⌊a * T⌋₊ + (⌊b * T⌋₊ - ⌊a * T⌋₊) = ⌊b * T⌋₊ := by have := le T; omega
  have bl : (⌊b * T⌋₊ : ℝ) / T ≤ b := by
    rw [div_le_iff₀ T']; exact Nat.floor_le (mul_nonneg bm.1 T'.le)
  have := H T c1 ⌊a * T⌋₊ (⌊b * T⌋₊ - ⌊a * T⌋₊) (by rw [eq]; exact bl.trans hb) (by
    rw [Nat.cast_sub (le T), sub_div]; linarith [fa.1, fa.2, fb.1, fb.2]) a ⟨ha, hab.trans hb⟩
    (fun k hk => by
      have k1 : ((⌊a * T⌋₊ + k : ℕ) : ℝ) / T ≤ ⌊b * T⌋₊ / T := grid_le (by omega)
      have k2 : (⌊a * T⌋₊ : ℝ) / T ≤ ((⌊a * T⌋₊ + k : ℕ) : ℝ) / T := grid_le (by omega)
      rw [abs_le]; constructor <;> linarith [fa.1, fa.2, fb.1, fb.2]) x
  rwa [eq] at this

/-- A function that moves much less than a monotone one is constant. -/
lemma rigid {Φ b : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (H : ∀ κ > 0, ∃ ρ > 0, ∀ p ∈ Icc s t, ∀ q ∈ Icc s t,
    p ≤ q → q - p ≤ ρ → |Φ q - Φ p| ≤ κ * (b p - b q)) : Φ t = Φ s := by
  have key : ∀ κ > 0, |Φ t - Φ s| ≤ κ * (b s - b t) := fun κ hκ => by
    obtain ⟨ρ, ρ0, H⟩ := H κ hκ
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / ρ)
    have n0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hst) ρ0.le) hn
    set e := (t - s) / n with he
    have e0 : 0 ≤ e := div_nonneg (sub_nonneg.2 hst) n0.le
    have eρ : e ≤ ρ := by
      rw [he, div_le_iff₀ n0]; rw [div_lt_iff₀ ρ0] at hn; linarith
    have en : n * e = t - s := by rw [he]; field_simp
    have mem : ∀ k : ℕ, k ≤ n → s + k * e ∈ Icc s t := fun k hk => by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      constructor <;> nlinarith
    have go : ∀ k : ℕ, k ≤ n → |Φ (s + k * e) - Φ s| ≤ κ * (b s - b (s + k * e)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have a := ih (by omega)
        have c := H _ (mem k (by omega)) _ (mem (k + 1) hk) (by push_cast; linarith)
          (by push_cast; linarith)
        have := (abs_sub_le (Φ (s + (k + 1 : ℕ) * e)) (Φ (s + k * e)) (Φ s)).trans (add_le_add c a)
        linarith
    have := go n le_rfl
    rwa [en, add_sub_cancel] at this
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have w : 0 < |b s - b t| + 1 := by positivity
  refine (key (ε / (|b s - b t| + 1)) (by positivity)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ w]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (b s - b t)]) hε.le

/-- Averages of the squared slope change little over short times. -/
lemma beam_near (h : Cone β) {δ : ℝ} (hδ : 0 < δ) {s κ : ℝ} (hs : 0 ≤ s) (hκ : 0 < κ) (x : ℝ) :
    ∃ ρ > 0, ∀ p ∈ Icc s (1 - δ), ∀ q ∈ Icc s (1 - δ), |p - q| ≤ ρ →
      |heat (p - s).toNNReal (beam β p) x - heat (q - s).toNNReal (beam β q) x| ≤ κ := by
  have C0 := bound_pos h hδ
  set C := bound β δ with hC
  obtain ⟨ρ, ρ0, tm⟩ := drift_time h hδ (show 0 < κ / 4 by positivity)
  refine ⟨min ρ ((κ / (4 * C)) ^ 2), by positivity, fun p hp q hq hpq => ?_⟩
  have p1 : p ∈ Ico (0 : ℝ) 1 := ⟨hs.trans hp.1, by linarith [hp.2]⟩
  have q1 : q ∈ Ico (0 : ℝ) 1 := ⟨hs.trans hq.1, by linarith [hq.2]⟩
  have mp := beam_mild h p1
  have mq := beam_mild h q1
  have a := heat_bdd (mp.sub mq) (A := κ / 2) (fun y => by
    have a1 := square_gap (drift_abs h p1 y) (drift_abs h q1 y)
    have a2 := tm p ⟨p1.1, hp.2⟩ q ⟨q1.1, hq.2⟩ (hpq.trans (min_le_left _ _)) y
    rw [beam, beam]; linarith) (p - s).toNNReal x
  rw [heat_sub mp mq] at a
  have b := heat_delay (by positivity : 0 < 2 * C) (beam_lip h hδ ⟨q1.1, hq.2⟩) (p - s).toNNReal
    (q - s).toNNReal x
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hp.1), Real.coe_toNNReal _ (sub_nonneg.2 hq.1),
    sub_sub_sub_cancel_right] at b
  have r : √|p - q| ≤ κ / (4 * C) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hpq.trans (min_le_right _ _)⟩
  have r2 : 2 * C * √|p - q| ≤ κ / 2 := by
    calc 2 * C * √|p - q| ≤ 2 * C * (κ / (4 * C)) := by gcongr
      _ = κ / 2 := by field_simp; ring
  exact (abs_sub_le _ _ _).trans (by linarith)

/-- **The equation for the value function**, integrated in time. -/
theorem front_mild (h : Cone β) (hγ : Falls β γ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1)
    (x : ℝ) : front β s x = heat (t - s).toNNReal (front β t) x +
      (∫ r in s..t, γ r * heat (r - s).toNNReal (fun y => drift β r y ^ 2) x) / 2 := by
  set δ := 1 - t with hδ
  have δ0 : 0 < δ := by linarith
  have et : 1 - δ = t := by rw [hδ]; ring
  set G : ℝ → ℝ := fun r => heat (r - s).toNNReal (beam β r) x with hG
  have unit : ∀ p ∈ Icc s t, p ∈ Icc (0 : ℝ) 1 := fun p hp => ⟨hs.trans hp.1, hp.2.trans ht.le⟩
  have near : ∀ κ > 0, ∃ ρ > 0, ∀ p ∈ Icc s t, ∀ q ∈ Icc s t, |p - q| ≤ ρ → |G p - G q| ≤ κ :=
    fun κ hκ => by
      have := beam_near h δ0 hs hκ x
      rwa [et] at this
  have cG : ContinuousOn G (Icc s t) := by
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨ρ, ρ0, H⟩ := near (ε / 2) (half_pos hε)
    refine ⟨ρ, ρ0, fun q hq hqp => ?_⟩
    rw [Real.dist_eq] at hqp ⊢
    exact (H q hq p hp hqp.le).trans_lt (half_lt_self hε)
  have iG : ∀ p ∈ Icc s t, ∀ q ∈ Icc s t, IntervalIntegrable (fun r => γ r * G r) volume p q :=
    fun p hp q hq => (hγ.part (unit p hp) (unit q hq)).mul_continuousOn
      (cG.mono (uIcc_subset_Icc hp hq))
  have sm := left_mem_Icc.2 hst
  set Φ : ℝ → ℝ := fun r => heat (r - s).toNNReal (front β r) x + (∫ q in s..r, γ q * G q) / 2 with hΦ
  have flat : Φ t = Φ s := by
    refine rigid (b := β) hst fun κ hκ => ?_
    obtain ⟨ρ, ρ0, B⟩ := front_block h δ0 (half_pos hκ)
    obtain ⟨ρ', ρ0', N⟩ := near κ hκ
    refine ⟨min ρ ρ', by positivity, fun p hp q hq hpq hρ => ?_⟩
    have p1 := unit p hp
    have q1 := unit q hq
    have pI : p ∈ Ico (0 : ℝ) 1 := ⟨p1.1, hp.2.trans_lt ht⟩
    have B := B p q p1.1 hpq (by rw [et]; exact hq.2) (hρ.trans (min_le_left _ _))
    have m1 := (front_lip h p1).short.mild
    have m2 := (heat_lip (front_lip h q1) (q - p).toNNReal).short.mild
    have m3 := beam_mild h pI
    have a := heat_bdd ((m1.sub m2).sub ((Mild.const _).mul m3)) B (p - s).toNNReal x
    rw [heat_sub (m1.sub m2) ((Mild.const _).mul m3), heat_sub m1 m2, heat_smul,
      heat_heat (front_lip h q1).short.mild, ← Real.toNNReal_add (sub_nonneg.2 hp.1)
        (sub_nonneg.2 hpq), show p - s + (q - p) = q - s by ring] at a
    have cell := hγ.cell p1 q1
    have i1 := iG p hp q hq
    have i2 := (hγ.part p1 q1).mul_const (G p)
    have c : |(∫ r in p..q, γ r * G r) - (β p - β q) * G p| ≤ κ * (β p - β q) := by
      rw [← cell, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub i1 i2,
        ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hpq (Eventually.of_forall fun r hr => ?_)
        ((hγ.part p1 q1).const_mul κ)
      have r1 : r ∈ Icc s t := ⟨hp.1.trans hr.1.le, hr.2.trans hq.2⟩
      have g0 := hγ.pos r (unit r r1)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg g0, mul_comm κ]
      refine mul_le_mul_of_nonneg_left (N r r1 p hp ?_) g0
      rw [abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2, hρ.trans (min_le_right _ _)]
    have add := intervalIntegral.integral_add_adjacent_intervals (iG s sm p hp) i1
    have a' := abs_le.1 a
    have c' := abs_le.1 c
    simp only [hΦ]
    rw [← add, abs_le]
    simp only [hG] at a' c' ⊢
    constructor <;> linarith [a'.1, a'.2, c'.1, c'.2]
  simp only [hΦ, sub_self, Real.toNNReal_zero, intervalIntegral.integral_same, zero_div, add_zero] at flat
  have z : heat 0 (front β s) x = front β s x := by simp [heat, gau, gaussianReal_zero_var]
  rw [z] at flat
  exact flat.symm

end GaussianRounds

#print axioms GaussianRounds.front_mild
