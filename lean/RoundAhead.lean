import RoundTally
import RoundMerge

/-! The curvature inequality for finitely many slopes and a smoothed absolute value. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {f : ℝ → ℝ} {a l m : ℝ} {q0 q1 q2 : ℝ → ℝ}

/-- Even Lipschitz functions whose exponentials belong to the class for all weights up to `a`. -/
structure Good (f : ℝ → ℝ) (a : ℝ) : Prop where
  short : Short f
  even : ∀ x, f (-x) = f x
  arch : ∀ m, 0 < m → m ≤ a → ∃ p, Arch p ∧ p 0 = fun x => Real.exp (m * f x)

lemma Good.down (h : Good f a) (hl : l ≤ a) : Good f l :=
  ⟨h.short, h.even, fun m h0 h1 => h.arch m h0 (h1.trans hl)⟩

lemma good_sabs (hr : 0 < a) : Good (sabs a) a :=
  ⟨(sabs_lip hr).short, fun x => by simp only [sabs, mul_neg, Real.cosh_neg], fun _ h0 h1 =>
    arch_sabs h0 h1⟩

/-- The logarithmic average belongs to the class. -/
lemma Good.back (h : Good f a) (h0 : 0 ≤ l) (hl : l ≤ a) (d : ℝ≥0) : Good (back l d f) l := by
  refine ⟨back_short h0 d h.short, fun x => ?_, fun m m0 hm => ?_⟩
  · have e : ∀ g : ℝ → ℝ, (∀ y, g (-y) = g y) → heat d g (-x) = heat d g x := fun g hg => by
      rw [heat_neg]; congr 1; ext y; exact hg y
    unfold GaussianRounds.back
    split_ifs
    · exact e f h.even
    · rw [e _ fun y => by simp only [h.even]]
  · have l0 : 0 < l := m0.trans_le hm
    obtain ⟨p, A, e⟩ := h.arch l l0 hl
    obtain ⟨q, Q, e'⟩ := (A.heat d).power (θ := m / l) (by positivity) ((div_le_one l0).2 hm)
    refine ⟨q, Q, ?_⟩
    rw [e']
    ext x
    rw [e, ← exp_back l0.ne' h.short, ← Real.exp_mul]
    congr 1; field_simp

lemma good_run {l : ℕ → ℝ} {d : ℕ → ℝ≥0} (hl : ∀ i, 0 ≤ l i) (h : Good f a) (n : ℕ) : ∀ k,
    (∀ i j, k ≤ i → i ≤ j → j < k + n → l i ≤ l j) → (∀ i, k ≤ i → i < k + n → l i ≤ a) →
      (∀ m ≤ a, (∀ i, k ≤ i → i < k + n → m ≤ l i) → Good (run l d f k n) m) := by
  induction n with
  | zero => exact fun k _ _ m hm _ => h.down hm
  | succ n ih =>
    intro k mono ha m _ hm
    have h1 := ih (k + 1) (fun i j h1 h2 h3 => mono i j (by omega) h2 (by omega))
      (fun i h1 h2 => ha i (by omega) (by omega)) (l k) (ha k le_rfl (by omega))
      fun i h1 h2 => mono k i le_rfl (by omega) (by omega)
    exact (h1.back (hl k) le_rfl (d k)).down (hm k le_rfl (by omega))

/-- Change of the weight in a density. -/
lemma Good.turn (B : Bell q0 q1 q2) (h : Good f a) (l0 : 0 ≤ l) (hl : l ≤ m) (hm : m ≤ a) (D : ℝ≥0) :
    ∃ r0 r1 r2, Bell r0 r1 r2 ∧
      ∀ x, r0 x = q0 x * Real.exp (-((m - l) * GaussianRounds.back m D f x)) := by
  rcases eq_or_lt_of_le (l0.trans hl) with h0 | m0
  · subst h0
    have : l = 0 := le_antisymm hl l0
    subst this
    exact ⟨q0, q1, q2, B, fun x => by simp⟩
  have G := h.back (l0.trans hl) hm D
  obtain ⟨p, A, e⟩ := G.arch m m0 le_rfl
  have S := A.site
  have J := A.toJet
  set v := fun x => (m - l) * GaussianRounds.back m D f x
  have ml : 0 ≤ (m - l) / m := div_nonneg (by linarith) m0.le
  have ev : v = fun x => (m - l) / m * Real.log (p 0 x) := by
    ext x; simp only [v]; rw [e, Real.log_exp]; field_simp
  have d0 : ∀ x, HasDerivAt v ((m - l) / m * co p 0 x) x := fun x => by
    rw [ev]
    refine ((J.der 0 x).log (J.pos x).ne').const_mul _
  have d1 : ∀ x, HasDerivAt (fun x => (m - l) / m * co p 0 x) ((m - l) / m * co p 1 x) x := fun x =>
    (co_deriv J x 0 (by norm_num)).const_mul _
  have mv : Mild fun x => Real.exp (-v x) := by
    have := G.short.exp (-(m - l))
    simpa only [v, neg_mul] using this
  refine ⟨_, _, _, B.mul d0 d1 (fun x => by simp only [v, G.even]) mv
    ((Flat.const _).mul (co_flat J 0)).mild ((Flat.const _).mul (co_flat J 1)).mild ?_ (fun x hx => ?_)
    (fun y w hy hw => ?_), fun x => rfl⟩
  · refine monotone_of_hasDerivAt_nonneg d1 fun x => ?_
    exact mul_nonneg ml (A.up x).le
  · refine mul_nonneg ml ?_
    have := mono_right S.d0 (fun x _ => (A.up x).le) 0 x le_rfl hx
    rwa [S.b00] at this
  · refine mul_le_mul_of_nonneg_left ?_ ml
    have := mono_right (f := fun x => -co p 1 x) (fun x => (S.d1 x).neg) (fun x hx => by
      have a1 := S.zpos hx
      have a2 := A.up x
      nlinarith [mul_nonneg a1 a2.le]) y w hy hw
    linarith

/-- An average with weight `l` of an average with weight `m` as one integral. -/
lemma Good.join (B : Bell q0 q1 q2) (h : Good f a) (l0 : 0 ≤ l) (hl : l ≤ m) (hm : m ≤ a) (D : ℝ≥0) :
    ∃ r0 r1 r2, Bell r0 r1 r2 ∧ ∀ s ≤ D, ∀ φ, Mild φ →
      ∫ x, q0 x * (Real.exp (l * GaussianRounds.back m D f x) *
        tilt m s (GaussianRounds.back m (D - s) f) φ x) =
      ∫ x, heat s r0 x * (Real.exp (m * GaussianRounds.back m (D - s) f x) * φ x) := by
  obtain ⟨r0, r1, r2, R, e⟩ := h.turn B l0 hl hm D
  refine ⟨r0, r1, r2, R, fun s hs φ mφ => ?_⟩
  have m0 := l0.trans hl
  have sb := back_short m0 (D - s) h.short
  rw [← heat_symm R.t0 ((sb.exp m).mul mφ) s]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e1 : heat s (fun y => Real.exp (m * GaussianRounds.back m (D - s) f y)) x =
      Real.exp (m * GaussianRounds.back m D f x) := by
    rw [← exp_back' sb, back_back m h.short, add_tsub_cancel_of_le hs]
  have e2 : (fun y => φ y * Real.exp (m * GaussianRounds.back m (D - s) f y)) =
      fun y => Real.exp (m * GaussianRounds.back m (D - s) f y) * φ y := by ext y; ring
  simp only [tilt, e1, e2, e]
  have p := (Real.exp_pos (m * GaussianRounds.back m D f x)).ne'
  have e3 : Real.exp (-((m - l) * GaussianRounds.back m D f x)) =
      Real.exp (l * GaussianRounds.back m D f x) / Real.exp (m * GaussianRounds.back m D f x) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [e3]; ring

lemma Flat.tilt {φ : ℝ → ℝ} (hφ : Flat φ) (h : Short f) {d : ℝ≥0} (hd : d ≠ 0) :
    Flat (tilt l d f φ) := by
  have m := hφ.mild
  obtain ⟨_, C, hC⟩ := hφ
  exact ⟨(heat_cont hd (m.mul (h.exp l))).measurable.div (heat_cont hd (h.exp l)).measurable, C,
    tilt_abs h m hC⟩

/-- Density of the optimal motion after `n + 1` steps. -/
lemma pull_bell {l : ℕ → ℝ} {d : ℕ → ℝ≥0} (hl : ∀ i, 0 ≤ l i) (hd : ∀ i, d i ≠ 0) (n : ℕ) :
    ∀ f, (∀ i j, i ≤ j → j < n + 1 → l i ≤ l j) → Good f (l n) →
      ∃ q0 q1 q2, Bell q0 q1 q2 ∧ ∀ φ, Flat φ →
        pull l d f φ 0 (n + 1) 0 = ∫ x, q0 x * (Real.exp (l n * f x) * φ x) := by
  induction n with
  | zero =>
    intro f _ h
    have c : 0 < heat (d 0) (fun y => Real.exp (l 0 * f y)) 0 := heat_exp_pos h.short _ _ _
    refine ⟨_, _, _, (bell_gauss (hd 0)).scale (inv_pos.2 c), fun φ _ => ?_⟩
    change tilt (l 0) (d 0) f φ 0 = _
    rw [tilt, heat_kernel (hd 0), div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  | succ n ih =>
    intro f mono h
    have hn : l n ≤ l (n + 1) := mono n (n + 1) (by omega) (by omega)
    have G := (h.back (hl (n + 1)) le_rfl (d (n + 1))).down hn
    obtain ⟨q0, q1, q2, B, e⟩ := ih _ (fun i j h1 h2 => mono i j h1 (by omega)) G
    obtain ⟨r0, r1, r2, R, e'⟩ := h.join B (hl n) hn le_rfl (d (n + 1))
    refine ⟨_, _, _, R.heat (d (n + 1)), fun φ mφ => ?_⟩
    have k := e' (d (n + 1)) le_rfl φ mφ.mild
    rw [tsub_self, back_zero] at k
    rw [← k, pull_add (n + 1) 1 0]
    simp only [zero_add]
    exact e _ (mφ.tilt h.short (hd (n + 1)))

/-- Derivatives on shorter intervals give derivatives on the whole interval. -/
lemma glue {G : ℝ → ℝ} {D : ℝ} (h : ∀ s0 ∈ Ioo 0 D, ∃ M M1 M2 : ℝ → ℝ, ∀ s ∈ Ioo s0 D,
    HasDerivAt G (M s) s ∧ HasDerivAt M (M1 s) s ∧ HasDerivAt M1 (M2 s) s ∧ 0 < M s ∧
      (0 ≤ M1 s → 3 / 2 * M1 s ^ 2 ≤ M s * M2 s)) : ∃ M M1 M2 : ℝ → ℝ, ∀ s ∈ Ioo 0 D,
    HasDerivAt G (M s) s ∧ HasDerivAt M (M1 s) s ∧ HasDerivAt M1 (M2 s) s ∧ 0 < M s ∧
      (0 ≤ M1 s → 3 / 2 * M1 s ^ 2 ≤ M s * M2 s) := by
  refine ⟨deriv G, deriv (deriv G), deriv (deriv (deriv G)), fun s hs => ?_⟩
  obtain ⟨M, M1, M2, hM⟩ := h (s / 2) ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
  have nb : ∀ r ∈ Ioo (s / 2) D, Ioo (s / 2) D ∈ 𝓝 r := fun r hr => isOpen_Ioo.mem_nhds hr
  have e0 : ∀ r ∈ Ioo (s / 2) D, deriv G r = M r := fun r hr => (hM r hr).1.deriv
  have e1 : ∀ r ∈ Ioo (s / 2) D, HasDerivAt (deriv G) (M1 r) r := fun r hr =>
    (hM r hr).2.1.congr_of_eventuallyEq (by filter_upwards [nb r hr] with x hx using e0 x hx)
  have e2 : ∀ r ∈ Ioo (s / 2) D, HasDerivAt (deriv (deriv G)) (M2 r) r := fun r hr =>
    (hM r hr).2.2.1.congr_of_eventuallyEq (by
      filter_upwards [nb r hr] with x hx using (e1 x hx).deriv)
  have ms : s ∈ Ioo (s / 2) D := ⟨by linarith [hs.1], hs.2⟩
  have H := hM s ms
  rw [(e2 s ms).deriv, (e1 s ms).deriv, e0 s ms]
  exact ⟨H.1, e1 s ms, e2 s ms, H.2.2.2⟩

/-- **Curvature inequality for a smoothed absolute value.** Take finitely many constant slopes that
are nonnegative and nondecreasing in time, and the terminal value `sabs r` with `r` at least as
large as every slope. Let `G s` be the mean square slope of the optimal motion from zero at time `s`
inside a step of slope `m`. Then `G` has three derivatives, the first one `M` is positive, and
`M' ≥ 0` implies `3 / 2 * M' ^ 2 ≤ M * M''`. -/
theorem smooth_curved {l l' : ℕ → ℝ} {d d' : ℕ → ℝ≥0} {k n : ℕ} {m r : ℝ} {D : ℝ≥0}
    (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, 0 ≤ l' i) (mono : ∀ i j, i ≤ j → j < k → l i ≤ l j)
    (mono' : ∀ i j, i ≤ j → j < n → l' i ≤ l' j) (lm : ∀ i < k, l i ≤ m) (ml : ∀ i < n, m ≤ l' i)
    (hd : ∀ i, d i ≠ 0) (hd' : ∀ i, d' i ≠ 0) (hm : 0 < m) (hr : m ≤ r) (hr' : ∀ i < n, l' i ≤ r) :
    ∃ M M1 M2 : ℝ → ℝ, ∀ s ∈ Ioo (0 : ℝ) D, HasDerivAt (fun s => inner l d k m D
      (run l' d' (sabs r) 0 n) (pull l' d' (sabs r) (th r) 0 n) s.toNNReal) (M s) s ∧
        HasDerivAt M (M1 s) s ∧ HasDerivAt M1 (M2 s) s ∧ 0 < M s ∧
          (0 ≤ M1 s → 3 / 2 * M1 s ^ 2 ≤ M s * M2 s) := by
  have r0 : 0 < r := hm.trans_le hr
  set F := run l' d' (sabs r) 0 n
  set V := pull l' d' (sabs r) (th r) 0 n
  have fine : Fine (sabs r) (th r) fun x => r * (1 - th r x * th r x) := by
    have p : ∀ x, 0 ≤ 1 - th r x * th r x := fun x => by
      have := th_abs r x
      have := abs_nonneg (th r x)
      rw [← abs_mul_abs_self]; nlinarith
    have c : Continuous (th r) := continuous_iff_continuousAt.2 fun x => (th_deriv r x).continuousAt
    refine ⟨⟨sabs_lip r0, monotone_of_hasDerivAt_nonneg (th_deriv r) fun x =>
      mul_nonneg r0.le (p x), fun x => (th_abs r x).le, fun y _ => sabs_deriv r0 y⟩, sabs_deriv r0,
      th_deriv r, fun x => mul_nonneg r0.le (p x), ⟨r, fun x => ?_⟩, by fun_prop⟩
    have := mul_self_nonneg (th r x)
    nlinarith
  have hF := run_fine' hl' hd' fine 0 n
  have good : Good F m := good_run hl' (good_sabs r0) n 0 (fun i j _ h2 h3 => mono' i j h2 (by omega))
    (fun i _ h2 => hr' i (by omega)) m hr fun i _ h2 => ml i (by omega)
  obtain ⟨p, A, e⟩ := good.arch m hm le_rfl
  have J := A.toJet
  have fV : Flat V := ⟨hF.mono.measurable, 1, hF.bdd⟩
  have p1 : p 1 = fun x => m * (V x * Real.exp (m * F x)) := by
    ext x
    have h1 := J.der 0 x
    rw [e] at h1
    refine h1.unique ((((hF.ders x).const_mul m).exp).congr_deriv ?_)
    ring
  have b0 : ∀ t x, bow p 0 t x = m * tilt m t.toNNReal F V x := fun t x => by
    change heat t.toNNReal (p 1) x / heat t.toNNReal (p 0) x = _
    rw [p1, heat_smul, e, tilt, mul_div_assoc]
  have td : ∀ t x, tide p t x = Real.exp (m * GaussianRounds.back m t.toNNReal F x) := fun t x => by
    rw [exp_back' good.short, tide, e]
  refine glue fun s0 hs0 => ?_
  -- the average as an integral
  have key : ∃ q0 q1 q2 : ℝ → ℝ, ∃ c, Bell q0 q1 q2 ∧ 0 < c ∧ ∀ s ∈ Ioo s0 D, inner l d k m D F V
      s.toNNReal = c * tally p q0 s0 D (fun t x => bow p 0 t x ^ 2) s := by
    have sub : ∀ s ∈ Ioo s0 D, D - s.toNNReal = ((D : ℝ) - s).toNNReal := fun s hs => by
      rw [NNReal.sub_def, Real.coe_toNNReal _ (hs0.1.le.trans hs.1.le)]
    have add : ∀ s ∈ Ioo s0 D, (s - s0).toNNReal + s0.toNNReal = s.toNNReal := fun s hs => by
      rw [← Real.toNNReal_add (by linarith [hs.1]) hs0.1.le, sub_add_cancel]
    have rhs : ∀ (R : ℝ → ℝ) (s : ℝ), ∫ x, R x * (Real.exp (m * GaussianRounds.back m
        ((D : ℝ) - s).toNNReal F x) * tilt m ((D : ℝ) - s).toNNReal F V x ^ 2) =
        (m ^ 2)⁻¹ * ∫ x, R x * (tide p (D - s) x * bow p 0 (D - s) x ^ 2) := fun R s => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [b0, td]; field_simp
    have ne : ∀ s ∈ Ioo s0 D, ((D : ℝ) - s).toNNReal ≠ 0 := fun s hs =>
      (Real.toNNReal_pos.2 (by linarith [hs.2])).ne'
    have ns : ∀ s ∈ Ioo s0 D, s.toNNReal ≠ 0 := fun s hs =>
      (Real.toNNReal_pos.2 (hs0.1.trans hs.1)).ne'
    have n0 : s0.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hs0.1).ne'
    have le : ∀ s ∈ Ioo s0 D, s.toNNReal ≤ D := fun s hs => Real.toNNReal_le_iff_le_coe.2 hs.2.le
    rcases k with _ | k
    · have B := bell_gauss n0
      have c0 : 0 < Real.exp (m * GaussianRounds.back m D F 0) := Real.exp_pos _
      refine ⟨_, _, _, (Real.exp (m * GaussianRounds.back m D F 0))⁻¹ * (m ^ 2)⁻¹, B, by positivity,
        fun s hs => ?_⟩
      have sb := back_short hm.le ((D : ℝ) - s).toNNReal good.short
      have fW := (fV.tilt (l := m) good.short (ne s hs)).pow 2
      change tilt m s.toNNReal (GaussianRounds.back m (D - s.toNNReal) F)
        (fun x => tilt m (D - s.toNNReal) F V x ^ 2) 0 = _
      have e1 : heat s.toNNReal (fun y => Real.exp (m * GaussianRounds.back m (D - s.toNNReal) F y)) 0
          = Real.exp (m * GaussianRounds.back m D F 0) := by
        rw [← exp_back' (by rw [sub s hs]; exact sb), back_back m good.short,
          add_tsub_cancel_of_le (le s hs)]
      rw [tilt, e1, sub s hs, div_eq_inv_mul, mul_assoc]
      congr 1
      have mg : Mild fun y => tilt m ((D : ℝ) - s).toNNReal F V y ^ 2 *
        Real.exp (m * GaussianRounds.back m ((D : ℝ) - s).toNNReal F y) := fW.mild.mul (sb.exp m)
      unfold tally
      rw [← rhs, ← add s hs, add_comm, ← heat_heat mg, heat_kernel n0]
      have := heat_symm B.t0 mg (s - s0).toNNReal
      rw [← integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)] at this
      rw [this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    · obtain ⟨q0, q1, q2, Q, eQ⟩ := pull_bell hl hd k (GaussianRounds.back m D F)
        (fun i j h1 h2 => mono i j h1 h2) ((good.back hm.le le_rfl D).down (lm k (by omega)))
      obtain ⟨r0, r1, r2, R, eR⟩ := good.join Q (hl k) (lm k (by omega)) le_rfl D
      refine ⟨_, _, _, (m ^ 2)⁻¹, R.heat s0.toNNReal, by positivity, fun s hs => ?_⟩
      have sb := back_short hm.le ((D : ℝ) - s).toNNReal good.short
      have fW := (fV.tilt (l := m) good.short (ne s hs)).pow 2
      have h1 := eQ (tilt m s.toNNReal (GaussianRounds.back m (D - s.toNNReal) F)
        fun x => tilt m (D - s.toNNReal) F V x ^ 2) (by
          rw [sub s hs]; exact fW.tilt sb (ns s hs))
      have h2 := eR s.toNNReal (le s hs) (fun x => tilt m (D - s.toNNReal) F V x ^ 2) (by
        rw [sub s hs]; exact fW.mild)
      unfold inner
      rw [h1, h2, sub s hs, rhs]
      unfold tally
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [heat_heat R.t0.mild, add s hs]
  obtain ⟨q0, q1, q2, c, B, c0, hc⟩ := key
  obtain ⟨M, M1, M2, hM⟩ := arch_curved A B s0 D
  refine ⟨fun s => c * M s, fun s => c * M1 s, fun s => c * M2 s, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM s hs
  refine ⟨(h1.const_mul c).congr_of_eventuallyEq ?_, h2.const_mul c, h3.const_mul c,
    mul_pos c0 h4, fun h => ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx using hc x hx
  · have := mul_le_mul_of_nonneg_left (h5 (nonneg_of_mul_nonneg_right h c0)) (sq_nonneg c)
    calc _ = c ^ 2 * (3 / 2 * M1 s ^ 2) := by ring
      _ ≤ c ^ 2 * (M s * M2 s) := this
      _ = _ := by ring

end GaussianRounds

#print axioms GaussianRounds.smooth_curved
