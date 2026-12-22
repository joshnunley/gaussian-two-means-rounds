import RoundBow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The class `Arch` is closed under Gaussian averages and powers, and contains the powers of the
hyperbolic cosine. So the value function of a smoothed problem belongs to it at every time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

variable {p : ℕ → ℝ → ℝ}

lemma sagf_iff {b1 b2 b3 : ℝ} (h : 0 < b1) :
    sagf b1 b2 b3 ≤ 0 ↔ 0 ≤ b2 ^ 2 - b1 * b3 - 2 * b1 ^ 3 := by
  have e : b2 ^ 2 - b1 * b3 - 2 * b1 ^ 3 = -(sagf b1 b2 b3) * (2 * b1) := by
    unfold sagf; field_simp; ring
  rw [e]
  constructor
  · intro h1; exact mul_nonneg (by linarith) (by linarith)
  · intro h1; have := nonneg_of_mul_nonneg_left h1 (by linarith : 0 < 2 * b1); linarith

lemma dropf_iff {b1 b2 b3 b4 : ℝ} (h : 0 < b1) : dropf b1 b2 b3 b4 ≤ 0 ↔
    -2 * b1 ^ 2 * b4 + 5 * b1 * b2 * b3 - 3 * b2 ^ 3 - 6 * b1 ^ 3 * b2 ≤ 0 := by
  have e : -2 * b1 ^ 2 * b4 + 5 * b1 * b2 * b3 - 3 * b2 ^ 3 - 6 * b1 ^ 3 * b2 =
      dropf b1 b2 b3 b4 * (4 * b1 ^ 2) := by
    unfold dropf; field_simp; ring
  rw [e]
  have p : 0 < 4 * b1 ^ 2 := by positivity
  constructor
  · intro h1; exact mul_nonpos_of_nonpos_of_nonneg h1 p.le
  · intro h1; by_contra hc
    exact absurd h1 (not_le.2 (mul_pos (not_le.1 hc) p))

lemma Arch.drift (h : Arch p) : Drift (bow p) := by
  have J := h.toJet
  refine ⟨fun n hn => bow_deriv J hn, fun t ht x => (bow_time J ht x).1,
    fun t ht x => (bow_time J ht x).2.1, fun t ht x => (bow_time J ht x).2.2.1,
    fun t ht x => (bow_time J ht x).2.2.2.1, bow_cont J, bow_bdd J,
    fun t x => co_heat_pos J h.up _ x, fun t => ?_⟩
  have := co_par (J.heat t.toNNReal) 0
  rw [neg_zero] at this
  constructor
  · have := this.2.2.1; unfold bow; linarith
  · have := this.2.2.2.2; unfold bow; linarith

/-- **The class is closed under Gaussian averages.** -/
theorem Arch.heat (h : Arch p) (d : ℝ≥0) : Arch fun j => heat d (p j) := by
  have D := h.drift
  have dd : (d : ℝ) ∈ Icc (0 : ℝ) d := ⟨d.2, le_rfl⟩
  have eb : ∀ n x, bow p n d x = co (fun j => GaussianRounds.heat d (p j)) n x := fun n x => by
    unfold bow; rw [Real.toNNReal_coe]
  have e0 : ∀ n x, bow p n 0 x = co p n x := fun n x => by rw [bow_zero]
  obtain ⟨k, hk, h1⟩ := h.lean
  obtain ⟨m, hm, h2⟩ := h.dip
  obtain ⟨k1, l1, u1⟩ := drift_lean (T := d) D 1 hk fun x => by
    rw [e0, e0, one_mul]; exact (le_abs_self _).trans (h1 x)
  obtain ⟨k2, l2, u2⟩ := drift_lean (T := d) D (-1) hk fun x => by
    rw [e0, e0, neg_one_mul]; exact (neg_le_abs _).trans (h1 x)
  have u3 : ∀ t ∈ Icc (0 : ℝ) d, ∀ x, |bow p 2 t x| ≤ (k1 + k2) * bow p 1 t x := fun t ht x => by
    have a := u1 t ht x
    have b := u2 t ht x
    have p0 := D.pos t x
    have q1 := mul_nonneg l1 p0.le
    have q2 := mul_nonneg l2 p0.le
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨k3, l3, u4⟩ := drift_dip (T := d) D hm u3 fun x => by rw [e0, e0]; exact h2 x
  have u5 := drift_conv (T := d) D l3 u4 fun x => by
    rw [e0, e0, e0]; exact (sagf_iff (h.up x)).2 (h.conv x)
  have u6 := drift_drop (T := d) D (by positivity) u3 u5 fun x hx => by
    rw [e0, e0, e0, e0]; exact (dropf_iff (h.up x)).2 (h.drop x hx)
  refine ⟨h.toJet.heat d, fun x => ?_, ⟨k1 + k2, by positivity, fun x => ?_⟩,
    ⟨k3, l3, fun x => ?_⟩, fun x => ?_, fun x hx => ?_⟩
  · exact co_heat_pos h.toJet h.up d x
  · rw [← eb, ← eb]; exact u3 d dd x
  · rw [← eb, ← eb]; exact u4 d dd x
  · have := u5 d dd x
    rw [sagf_iff (D.pos _ _)] at this
    simpa only [eb] using this
  · have := u6 d dd x hx
    rw [dropf_iff (D.pos _ _)] at this
    simpa only [eb] using this

/-- **The class is closed under powers between zero and one.** -/
theorem Arch.power (h : Arch p) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∃ q, Arch q ∧ q 0 = fun x => p 0 x ^ θ := by
  have J := h.toJet
  have co0 : ∀ x, co p 0 x = p 1 x / p 0 x := fun _ => rfl
  have sβ : ∀ n, Soft n fun x => θ * co p 0 x := fun n => (Soft.const θ n).mul (J.soft n 1)
  obtain ⟨q, Jq, q0, q1⟩ := jet_of (q := fun x => p 0 x ^ θ) sβ (fun x => by
      refine ((J.der 0 x).rpow_const (p := θ) (Or.inl (J.pos x).ne')).congr_deriv ?_
      rw [Real.rpow_sub_one (J.pos x).ne', co0, zero_add]
      ring) (fun x => Real.rpow_pos_of_pos (J.pos x) θ) (by
      obtain ⟨hm, A, c, hc, hA⟩ := J.mild
      have hA0 := Mild.nonneg hA
      refine ⟨hm.pow_const θ, 1 + A, c, hc, fun x => ?_⟩
      have p0 := J.pos x
      rw [abs_of_pos (Real.rpow_pos_of_pos p0 θ)]
      have e1 : p 0 x ^ θ ≤ 1 + p 0 x := by
        rcases le_total (p 0 x) 1 with h2 | h2
        · linarith [Real.rpow_le_one p0.le h2 h0.le]
        · have := Real.rpow_le_rpow_of_exponent_le h2 h1
          rw [Real.rpow_one] at this; linarith
      have e2 := (le_abs_self _).trans (hA x)
      have e3 : 1 ≤ Real.exp (c * |x|) := Real.one_le_exp (by positivity)
      nlinarith) (fun x => by rw [J.even])
  have e : ∀ n ≤ 6, ∀ x, co q n x = θ * co p n x := by
    intro n
    induction n with
    | zero =>
      intro _ x
      have : co q 0 x = q 1 x / q 0 x := rfl
      rw [this, q0, q1]
      exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (J.pos x) θ).ne'
    | succ n ih =>
      intro hn x
      have h1 := co_deriv Jq x n (by omega)
      rw [funext (ih (by omega))] at h1
      exact h1.unique ((co_deriv J x n (by omega)).const_mul θ)
  refine ⟨q, ?_, q0⟩
  obtain ⟨k, hk, hl⟩ := h.lean
  obtain ⟨m, hm, hd⟩ := h.dip
  refine ⟨Jq, fun x => ?_, ⟨k, hk, fun x => ?_⟩, ⟨m, hm, fun x => ?_⟩, fun x => ?_,
    fun x hx => ?_⟩
  · rw [e 1 (by norm_num)]; exact mul_pos h0 (h.up x)
  · rw [e 1 (by norm_num), e 2 (by norm_num), abs_mul, abs_of_pos h0]
    nlinarith [mul_le_mul_of_nonneg_left (hl x) h0.le]
  · rw [e 1 (by norm_num), e 3 (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (hd x) h0.le]
  · rw [e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)]
    have a := mul_nonneg (sq_nonneg θ) (h.conv x)
    have b : 0 ≤ θ ^ 2 * (1 - θ) * (2 * co p 1 x ^ 3) := by
      have := h.up x
      have : 0 ≤ 1 - θ := by linarith
      positivity
    nlinarith
  · rw [e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num)]
    have a := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ θ ^ 3) (h.drop x hx)
    have n2 : co p 2 x ≤ 0 := right_neg (fun x => co_deriv J x 1 (by norm_num))
      (fun x => co_deriv J x 2 (by norm_num)) h.up (by
        have := (co_par J 0).2.2.1; rw [neg_zero] at this; linarith)
      (fun x => (sagf_iff (h.up x)).2 (h.conv x)) hx
    have b : 0 ≤ θ ^ 3 * (1 - θ) * (6 * co p 1 x ^ 3 * -co p 2 x) := by
      have := h.up x
      have : 0 ≤ 1 - θ := by linarith
      have : 0 ≤ -co p 2 x := by linarith
      positivity
    nlinarith

/-! The smoothed absolute value `log (2 cosh (r x)) / r`. -/

/-- The hyperbolic tangent of `r x`. -/
def th (r x : ℝ) : ℝ := Real.sinh (r * x) / Real.cosh (r * x)

lemma th_deriv (r x : ℝ) : HasDerivAt (th r) (r * (1 - th r x * th r x)) x := by
  have hc := (Real.cosh_pos (r * x)).ne'
  have h1 : HasDerivAt (fun x => r * x) r x := by
    have := (hasDerivAt_id x).const_mul r
    rwa [mul_one] at this
  refine (h1.sinh.div h1.cosh hc).congr_deriv ?_
  unfold th; field_simp

lemma th_abs (r x : ℝ) : |th r x| < 1 := by
  unfold th
  rw [abs_div, abs_of_pos (Real.cosh_pos _), div_lt_one (Real.cosh_pos _), abs_lt]
  have h1 := Real.exp_pos (r * x)
  have h2 := Real.exp_pos (-(r * x))
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith

lemma th_soft (r : ℝ) : ∀ n, Soft n (th r)
  | 0 => ⟨1, fun x => (th_abs r x).le⟩
  | n + 1 => ⟨⟨1, fun x => (th_abs r x).le⟩, _, th_deriv r,
      (Soft.const r n).mul ((Soft.const 1 n).sub ((th_soft r n).mul (th_soft r n)))⟩

lemma th_neg (r x : ℝ) : th r (-x) = -th r x := by
  unfold th; rw [mul_neg, Real.sinh_neg, Real.cosh_neg, neg_div]

lemma th_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) : 0 ≤ th r x :=
  div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le

/-- The smoothed absolute value. -/
def sabs (r x : ℝ) : ℝ := r⁻¹ * Real.log (2 * Real.cosh (r * x))

lemma sabs_deriv {r : ℝ} (hr : 0 < r) (x : ℝ) : HasDerivAt (sabs r) (th r x) x := by
  have hc := Real.cosh_pos (r * x)
  have h1 : HasDerivAt (fun x => r * x) r x := by
    have := (hasDerivAt_id x).const_mul r
    rwa [mul_one] at this
  refine (((h1.cosh.const_mul 2).log (by positivity)).const_mul r⁻¹).congr_deriv ?_
  unfold th; field_simp

lemma sabs_near {r : ℝ} (hr : 0 < r) (x : ℝ) : |x| ≤ sabs r x ∧ sabs r x ≤ |x| + r⁻¹ * Real.log 2 := by
  have e : 2 * Real.cosh (r * x) = Real.exp (r * |x|) * (1 + Real.exp (-(2 * (r * |x|)))) := by
    have e1 : Real.cosh (r * x) = Real.cosh (r * |x|) := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      rw [mul_neg, Real.cosh_neg]
    rw [e1, Real.cosh_eq, mul_add, ← Real.exp_add, mul_one]
    have : r * |x| + -(2 * (r * |x|)) = -(r * |x|) := by ring
    rw [this]; ring
  have p := Real.exp_pos (-(2 * (r * |x|)))
  have l : Real.exp (-(2 * (r * |x|))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := abs_nonneg x
    have : 0 ≤ r * |x| := by positivity
    linarith)
  unfold sabs
  rw [e, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, mul_add,
    inv_mul_cancel_left₀ hr.ne']
  have a := Real.log_nonneg (by linarith : 1 ≤ 1 + Real.exp (-(2 * (r * |x|))))
  have b := Real.log_le_log (by positivity) (by linarith : 1 + Real.exp (-(2 * (r * |x|))) ≤ 2)
  have i : 0 < r⁻¹ := inv_pos.2 hr
  constructor
  · have := mul_nonneg i.le a; linarith
  · have := mul_le_mul_of_nonneg_left b i.le; linarith

lemma sabs_lip {r : ℝ} (hr : 0 < r) : Lip 1 (sabs r) := fun x y => by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := sabs r) (f' := th r)
    (s := univ) (x := y) (y := x) (C := 1) (fun z _ => (sabs_deriv hr z).hasDerivWithinAt)
    (fun z _ => (th_abs r z).le) convex_univ (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using this

/-- **Exponentials of the smoothed absolute value belong to the class.** -/
theorem arch_sabs {r m : ℝ} (hm : 0 < m) (hr : m ≤ r) :
    ∃ q, Arch q ∧ q 0 = fun x => Real.exp (m * sabs r x) := by
  have r0 : 0 < r := hm.trans_le hr
  have sβ : ∀ n, Soft n fun x => m * th r x := fun n => (Soft.const m n).mul (th_soft r n)
  obtain ⟨q, J, q0, q1⟩ := jet_of (q := fun x => Real.exp (m * sabs r x)) sβ (fun x => by
      refine ((sabs_deriv r0 x).const_mul m).exp.congr_deriv ?_
      ring) (fun x => Real.exp_pos _) ((sabs_lip r0).short.exp m) (fun x => by
      simp only [sabs, mul_neg, Real.cosh_neg])
  have e0 : ∀ x, co q 0 x = m * th r x := fun x => by
    have : co q 0 x = q 1 x / q 0 x := rfl
    rw [this, q0, q1]
    exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'
  have T := th_deriv r
  have e1 : ∀ x, co q 1 x = m * r * (1 - th r x ^ 2) := fun x => by
    have h1 := co_deriv J x 0 (by norm_num)
    rw [funext e0] at h1
    refine h1.unique (((T x).const_mul m).congr_deriv ?_)
    ring
  have e2 : ∀ x, co q 2 x = -2 * m * r ^ 2 * (th r x * (1 - th r x ^ 2)) := fun x => by
    have h1 := co_deriv J x 1 (by norm_num)
    rw [funext e1] at h1
    refine h1.unique (((((T x).pow 2).const_sub 1).const_mul (m * r)).congr_deriv ?_)
    simp; ring
  have e3 : ∀ x, co q 3 x = -2 * m * r ^ 3 * ((1 - th r x ^ 2) * (1 - 3 * th r x ^ 2)) := fun x => by
    have h1 := co_deriv J x 2 (by norm_num)
    rw [funext e2] at h1
    refine h1.unique ((((T x).mul (((T x).pow 2).const_sub 1)).const_mul
      (-2 * m * r ^ 2)).congr_deriv ?_)
    simp; ring
  have e4 : ∀ x, co q 4 x = 8 * m * r ^ 4 * (th r x * (1 - th r x ^ 2) * (2 - 3 * th r x ^ 2)) :=
    fun x => by
    have h1 := co_deriv J x 3 (by norm_num)
    rw [funext e3] at h1
    refine h1.unique ((((((T x).pow 2).const_sub 1).mul
      ((((T x).pow 2).const_mul 3).const_sub 1)).const_mul (-2 * m * r ^ 3)).congr_deriv ?_)
    simp; ring
  have hs : ∀ x, 0 < 1 - th r x ^ 2 := fun x => by
    have h1 := th_abs r x
    have h2 := abs_nonneg (th r x)
    rw [← sq_abs]; nlinarith
  refine ⟨q, ⟨J, fun x => ?_, ⟨2 * r, by positivity, fun x => ?_⟩,
    ⟨4 * r ^ 2, by positivity, fun x => ?_⟩, fun x => ?_, fun x hx => ?_⟩, q0⟩
  · rw [e1]; have := hs x; positivity
  · have h1 := hs x
    have : |-2 * m * r ^ 2| = 2 * m * r ^ 2 := by
      rw [abs_of_nonpos (by nlinarith [mul_pos hm (pow_pos r0 2)])]; ring
    rw [e1, e2, abs_mul (-2 * m * r ^ 2), abs_mul (th r x), abs_of_pos h1, this]
    have h3 : 0 ≤ 2 * m * r ^ 2 * (1 - th r x ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (th_abs r x).le h3]
  · have h1 := hs x
    rw [e1, e3]
    have h3 : 0 ≤ 2 * m * r ^ 3 * (1 - th r x ^ 2) := by positivity
    nlinarith [mul_nonneg h3 h1.le]
  · have h1 := hs x
    rw [e1, e2, e3]
    have h3 : 0 ≤ 2 * m ^ 2 * r ^ 3 * (r - m) * (1 - th r x ^ 2) ^ 3 := by
      have : 0 ≤ r - m := by linarith
      positivity
    refine h3.trans (le_of_eq ?_)
    ring
  · have h1 := hs x
    have h2 := th_nonneg r0 hx
    rw [e1, e2, e3, e4]
    have h3 : 0 ≤ 12 * m ^ 3 * r ^ 5 * (r - m) * th r x * (1 - th r x ^ 2) ^ 4 := by
      have : 0 ≤ r - m := by linarith
      positivity
    refine le_trans (le_of_eq ?_) (neg_nonpos.2 h3)
    ring

end GaussianRounds

#print axioms GaussianRounds.Arch.heat
#print axioms GaussianRounds.Arch.power
#print axioms GaussianRounds.arch_sabs
