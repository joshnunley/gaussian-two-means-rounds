import RoundTime

/-! The curvature inequality at one time, from log-concavity and monotonicity of the density and
from the inequalities for the value function. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace GaussianRounds

/-- Chebyshev's inequality for two similarly ordered functions. -/
lemma cheb {w f g : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (h : ∀ x y, 0 ≤ (f x - f y) * (g x - g y))
    (i0 : Integrable w) (i1 : Integrable fun x => w x * f x) (i2 : Integrable fun x => w x * g x)
    (i3 : Integrable fun x => w x * (f x * g x)) :
    (∫ x, w x * f x) * ∫ x, w x * g x ≤ (∫ x, w x) * ∫ x, w x * (f x * g x) := by
  have e1 := integral_prod_mul (μ := volume) (ν := volume) w fun x => w x * (f x * g x)
  have e2 := integral_prod_mul (μ := volume) (ν := volume) (fun x => w x * (f x * g x)) w
  have e3 := integral_prod_mul (μ := volume) (ν := volume) (fun x => w x * f x) fun x => w x * g x
  have e4 := integral_prod_mul (μ := volume) (ν := volume) (fun x => w x * g x) fun x => w x * f x
  have s1 : Integrable (fun q : ℝ × ℝ => w q.1 * (w q.2 * (f q.2 * g q.2)) +
      w q.1 * (f q.1 * g q.1) * w q.2) (volume.prod volume) := (i0.mul_prod i3).add (i3.mul_prod i0)
  have s2 : Integrable (fun q : ℝ × ℝ => w q.1 * f q.1 * (w q.2 * g q.2) +
      w q.1 * g q.1 * (w q.2 * f q.2)) (volume.prod volume) := (i1.mul_prod i2).add (i2.mul_prod i1)
  have key : 0 ≤ ∫ q : ℝ × ℝ, (w q.1 * (w q.2 * (f q.2 * g q.2)) + w q.1 * (f q.1 * g q.1) * w q.2) -
      (w q.1 * f q.1 * (w q.2 * g q.2) + w q.1 * g q.1 * (w q.2 * f q.2)) ∂(volume.prod volume) := by
    refine integral_nonneg fun q => ?_
    have := mul_nonneg (mul_nonneg (hw q.1) (hw q.2)) (h q.1 q.2)
    refine this.trans (le_of_eq ?_)
    ring
  rw [integral_sub s1 s2, integral_add (i0.mul_prod i3) (i3.mul_prod i0),
    integral_add (i1.mul_prod i2) (i2.mul_prod i1), e1, e2, e3, e4] at key
  linarith

/-- Functions that increase with the distance from the origin. -/
def Up (f : ℝ → ℝ) : Prop := ∀ x y, |x| ≤ |y| → f x ≤ f y

lemma up_of {f : ℝ → ℝ} (ev : ∀ x, f (-x) = f x) (h : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y) : Up f := by
  have e : ∀ x, f |x| = f x := fun x => by
    rcases abs_cases x with ⟨k, _⟩ | ⟨k, _⟩ <;> rw [k]
    exact ev x
  intro x y hxy
  rw [← e x, ← e y]; exact h _ _ (abs_nonneg x) hxy

lemma Up.both {f g : ℝ → ℝ} (hf : Up f) (hg : Up g) (x y : ℝ) : 0 ≤ (f x - f y) * (g x - g y) := by
  rcases le_total |x| |y| with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hf x y h]) (by linarith [hg x y h])
  · exact mul_nonneg (by linarith [hf y x h]) (by linarith [hg y x h])

lemma mono_right {f f' : ℝ → ℝ} (d : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x, 0 ≤ x → 0 ≤ f' x)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hx
      (hx.trans hxy : (0 : ℝ) ≤ y) hxy
  rw [(d x).deriv]
  exact h x (interior_subset hx)

/-- The value function at one time. Here `P` is the exponential of the value, `b0` and `b1` are
its first two logarithmic derivatives, `z` is half the logarithmic decay rate of `b1`,
`U = z' - b1`, and `V = U'`. -/
structure Site (P b0 b1 z U V : ℝ → ℝ) : Prop where
  mP : Mild P
  pos : ∀ x, 0 < P x
  dP : ∀ x, HasDerivAt P (P x * b0 x) x
  d0 : ∀ x, HasDerivAt b0 (b1 x) x
  d1 : ∀ x, HasDerivAt b1 (-2 * z x * b1 x) x
  dz : ∀ x, HasDerivAt z (U x + b1 x) x
  dU : ∀ x, HasDerivAt U (V x) x
  f0 : Flat b0
  f1 : Flat b1
  fz : Flat z
  fu : Flat fun x => b1 x * U x
  fv : Flat fun x => b1 x * V x
  h1 : ∀ x, 0 < b1 x
  hU : ∀ x, 0 ≤ U x
  hV : ∀ x, 0 ≤ x → V x ≤ z x * U x
  o0 : ∀ x, b0 (-x) = -b0 x
  oz : ∀ x, z (-x) = -z x
  e1 : ∀ x, b1 (-x) = b1 x
  eU : ∀ x, U (-x) = U x

section site
variable {q0 q1 q2 P b0 b1 z U V : ℝ → ℝ}

/-- The integral with three weights. -/
def tri (q0 q1 q2 P g0 g1 g2 : ℝ → ℝ) : ℝ :=
  ∫ x, q0 x * (P x * g0 x) + q1 x * (P x * g1 x) + q2 x * (P x * g2 x)

lemma tri_int (B : Bell q0 q1 q2) (mP : Mild P) {g0 g1 g2 : ℝ → ℝ} (h0 : Flat g0) (h1 : Flat g1)
    (h2 : Flat g2) : Integrable fun x =>
      q0 x * (P x * g0 x) + q1 x * (P x * g1 x) + q2 x * (P x * g2 x) :=
  (((B.t0.mul (mP.mul h0.mild)).add (B.t1.mul (mP.mul h1.mild))).add (B.t2.mul (mP.mul h2.mild))).int

/-- Three bounded weights. -/
def Trio (g0 g1 g2 : ℝ → ℝ) : Prop := Flat g0 ∧ Flat g1 ∧ Flat g2

lemma Trio.comb {g0 g1 g2 h0 h1 h2 : ℝ → ℝ} (a : Trio g0 g1 g2) (c : Trio h0 h1 h2) (r : ℝ) :
    Trio (fun x => g0 x + r * h0 x) (fun x => g1 x + r * h1 x) fun x => g2 x + r * h2 x :=
  ⟨a.1.add ((Flat.const r).mul c.1), a.2.1.add ((Flat.const r).mul c.2.1),
    a.2.2.add ((Flat.const r).mul c.2.2)⟩

/-- Linear relations between such integrals. -/
lemma tri_comb (B : Bell q0 q1 q2) (mP : Mild P) {g0 g1 g2 h0 h1 h2 : ℝ → ℝ}
    (a : Trio g0 g1 g2) (c : Trio h0 h1 h2) (r : ℝ) :
    tri q0 q1 q2 P g0 g1 g2 + r * tri q0 q1 q2 P h0 h1 h2 = tri q0 q1 q2 P
      (fun x => g0 x + r * h0 x) (fun x => g1 x + r * h1 x) fun x => g2 x + r * h2 x := by
  unfold tri
  rw [← integral_const_mul, ← integral_add (tri_int B mP a.1 a.2.1 a.2.2)
    ((tri_int B mP c.1 c.2.1 c.2.2).const_mul r)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

lemma tri_nil {g0 g1 g2 : ℝ → ℝ} (e0 : ∀ x, g0 x = 0) (e1 : ∀ x, g1 x = 0) (e2 : ∀ x, g2 x = 0) :
    tri q0 q1 q2 P g0 g1 g2 = 0 := by
  simp [tri, e0, e1, e2]

/-- The integral that belongs to three bounded weights. -/
def Trio.val (q0 q1 q2 P : ℝ → ℝ) {g0 g1 g2 : ℝ → ℝ} (_a : Trio g0 g1 g2) : ℝ :=
  tri q0 q1 q2 P g0 g1 g2

lemma Trio.val_comb (B : Bell q0 q1 q2) (mP : Mild P) {g0 g1 g2 h0 h1 h2 : ℝ → ℝ}
    (a : Trio g0 g1 g2) (c : Trio h0 h1 h2) (r : ℝ) :
    a.val q0 q1 q2 P + r * c.val q0 q1 q2 P = (a.comb c r).val q0 q1 q2 P := tri_comb B mP a c r

/-- Integration by parts against the density. -/
lemma tri_parts (B : Bell q0 q1 q2) (s : Site P b0 b1 z U V) {g g' : ℝ → ℝ}
    (d : ∀ x, HasDerivAt g (g' x) x) (h : Flat g) (h' : Flat g') :
    tri q0 q1 q2 P (fun x => b0 x * g x + g' x) g (fun _ => 0) = 0 := by
  have e := line_parts (f := q0) (f' := q1) (g := fun x => P x * g x)
    (g' := fun x => P x * (b0 x * g x + g' x)) B.d0
    (fun x => ((s.dP x).mul (d x)).congr_deriv (by ring)) B.t0 B.t1 (s.mP.mul h.mild)
    (s.mP.mul ((s.f0.mul h).add h').mild)
  have i0 := (B.t0.mul (s.mP.mul ((s.f0.mul h).add h').mild)).int
  have i1 := (B.t1.mul (s.mP.mul h.mild)).int
  have : tri q0 q1 q2 P (fun x => b0 x * g x + g' x) g (fun _ => 0) =
      (∫ x, q0 x * (P x * (b0 x * g x + g' x))) + ∫ x, q1 x * (P x * g x) := by
    unfold tri
    rw [← integral_add i0 i1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  rw [this, e]; ring

/-- Integration by parts twice. -/
lemma tri_parts2 (B : Bell q0 q1 q2) (s : Site P b0 b1 z U V) {g g' g'' : ℝ → ℝ}
    (d : ∀ x, HasDerivAt g (g' x) x) (d' : ∀ x, HasDerivAt g' (g'' x) x) (h : Flat g)
    (h' : Flat g') (h'' : Flat g'') :
    tri q0 q1 q2 P (fun x => -((b1 x + b0 x ^ 2) * g x + 2 * b0 x * g' x + g'' x)) (fun _ => 0) g =
      0 := by
  have fk : Flat fun x => b0 x * g x + g' x := (s.f0.mul h).add h'
  have fk' : Flat fun x => b1 x * g x + b0 x * g' x + g'' x :=
    ((s.f1.mul h).add (s.f0.mul h')).add h''
  have p1 := tri_parts B s (g := fun x => b0 x * g x + g' x) (g' := fun x =>
    b1 x * g x + b0 x * g' x + g'' x) (fun x => ((s.d0 x).mul (d x)).add (d' x)) fk fk'
  have e := line_parts (f := q1) (f' := q2) (g := fun x => P x * g x)
    (g' := fun x => P x * (b0 x * g x + g' x)) B.d1
    (fun x => ((s.dP x).mul (d x)).congr_deriv (by ring)) B.t1 B.t2 (s.mP.mul h.mild)
    (s.mP.mul fk.mild)
  have c : tri q0 q1 q2 P (fun _ => 0) (fun x => b0 x * g x + g' x) g = 0 := by
    have i1 := (B.t1.mul (s.mP.mul fk.mild)).int
    have i2 := (B.t2.mul (s.mP.mul h.mild)).int
    have : tri q0 q1 q2 P (fun _ => 0) (fun x => b0 x * g x + g' x) g =
        (∫ x, q1 x * (P x * (b0 x * g x + g' x))) + ∫ x, q2 x * (P x * g x) := by
      unfold tri
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    rw [this, e]; ring
  have z0 := Flat.const 0
  have := tri_comb B s.mP (h0 := fun x => b0 x * (b0 x * g x + g' x) + (b1 x * g x + b0 x * g' x +
    g'' x)) ⟨z0, fk, h⟩ ⟨(s.f0.mul fk).add fk', fk, z0⟩ (-1)
  rw [c, p1] at this
  rw [zero_add, mul_zero] at this
  refine Eq.trans ?_ this.symm
  congr 1 <;> ext x <;> ring

lemma Site.z0 (s : Site P b0 b1 z U V) : z 0 = 0 := by have := s.oz 0; rw [neg_zero] at this; linarith

lemma Site.b00 (s : Site P b0 b1 z U V) : b0 0 = 0 := by
  have := s.o0 0; rw [neg_zero] at this; linarith

lemma Site.zmono (s : Site P b0 b1 z U V) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : z x ≤ z y :=
  mono_right s.dz (fun x _ => add_nonneg (s.hU x) (s.h1 x).le) x y hx hxy

lemma Site.zpos (s : Site P b0 b1 z U V) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ z x := by
  have := s.zmono 0 x le_rfl hx; rwa [s.z0] at this

lemma Site.kmono (s : Site P b0 b1 z U V) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    z x - b0 x ≤ z y - b0 y :=
  mono_right (f := fun x => z x - b0 x) (f' := U)
    (fun x => ((s.dz x).sub (s.d0 x)).congr_deriv (by ring)) (fun x _ => s.hU x) x y hx hxy

lemma Site.kpos (s : Site P b0 b1 z U V) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ z x - b0 x := by
  have := s.kmono 0 x le_rfl hx; rwa [s.z0, s.b00, sub_zero] at this

/-- The quantity `Φ = 2 z ^ 2 - b1`. -/
lemma Site.phi (s : Site P b0 b1 z U V) : Up fun x => 2 * z x ^ 2 - b1 x := by
  refine up_of (fun x => by rw [s.oz, s.e1]; ring) (mono_right
    (f' := fun x => 4 * z x * (U x + b1 x) + 2 * z x * b1 x) (fun x => ?_) fun x hx => ?_)
  · refine ((((s.dz x).pow 2).const_mul 2).sub (s.d1 x)).congr_deriv ?_
    simp; ring
  · have := s.zpos hx; have := s.hU x; have := s.h1 x; positivity

lemma Site.s2 (s : Site P b0 b1 z U V) : Up fun x => 1 / 2 * z x ^ 2 + 1 / 2 * b1 x := by
  refine up_of (fun x => by rw [s.oz, s.e1]; ring) (mono_right
    (f' := fun x => z x * U x) (fun x => ?_) fun x hx => mul_nonneg (s.zpos hx) (s.hU x))
  refine ((((s.dz x).pow 2).const_mul (1 / 2)).add ((s.d1 x).const_mul (1 / 2))).congr_deriv ?_
  simp; ring

lemma Site.s1 (s : Site P b0 b1 z U V) : Up fun x => -(2 * U x - b1 x - z x ^ 2) := by
  refine up_of (fun x => by rw [s.oz, s.e1, s.eU]; ring) (mono_right
    (f' := fun x => 2 * (z x * U x - V x)) (fun x => ?_) fun x hx => by linarith [s.hV x hx])
  refine ((((s.dU x).const_mul 2).sub (s.d1 x)).sub ((s.dz x).pow 2)).neg.congr_deriv ?_
  simp; ring

lemma Bell.rate (B : Bell q0 q1 q2) (x y : ℝ) (hxy : x ≤ y) : -q1 x / q0 x ≤ -q1 y / q0 y := by
  rw [div_le_div_iff₀ (B.pos x) (B.pos y)]
  linarith [B.lc x y hxy]

lemma Bell.rate_pos (B : Bell q0 q1 q2) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ -q1 x / q0 x :=
  div_nonneg (by linarith [B.right hx]) (B.pos x).le

lemma Site.g1 (B : Bell q0 q1 q2) (s : Site P b0 b1 z U V) : Up fun x => 1 / 2 * (q2 x / q0 x) +
    -q1 x / q0 x * (z x - b0 x) + 1 / 2 * (z x - b0 x) ^ 2 := by
  refine up_of (fun x => ?_) fun x y hx hxy => ?_
  · rw [s.oz, s.o0, B.even, B.odd, B.even2]; ring
  · have a1 : q2 x / q0 x ≤ q2 y / q0 y := by
      rw [div_le_div_iff₀ (B.pos x) (B.pos y)]; linarith [B.hm x y hx hxy]
    have a2 : -q1 x / q0 x * (z x - b0 x) ≤ -q1 y / q0 y * (z y - b0 y) :=
      mul_le_mul (B.rate x y hxy) (s.kmono x y hx hxy) (s.kpos hx) (B.rate_pos (hx.trans hxy))
    have a3 := pow_le_pow_left₀ (s.kpos hx) (s.kmono x y hx hxy) 2
    linarith

lemma Site.ell (B : Bell q0 q1 q2) (s : Site P b0 b1 z U V) :
    Up fun x => -(U x - z x * (-q1 x / q0 x + 2 * z x - b0 x)) := by
  refine up_of (fun x => ?_) fun x y hx hxy => ?_
  · rw [s.oz, s.o0, s.eU, B.even, B.odd]; ring
  · have a1 := mono_right (f := fun x => -(U x - z x * (2 * z x - b0 x)))
      (f' := fun x => -V x + (U x + b1 x) * (2 * z x - b0 x) + z x * (2 * (U x + b1 x) - b1 x))
      (fun x => by
        refine ((s.dU x).sub ((s.dz x).mul (((s.dz x).const_mul 2).sub (s.d0 x)))).neg.congr_deriv ?_
        simp only [Pi.sub_apply]; ring)
      (fun x hx => by
        have k1 := s.hV x hx
        have k2 := s.zpos hx
        have k3 := s.kpos hx
        have k4 := s.hU x
        have k5 := s.h1 x
        have k6 := mul_nonneg (add_nonneg k4 k5.le) (add_nonneg k3 k2)
        have k7 := mul_nonneg k2 (add_nonneg k4 k5.le)
        nlinarith) x y hx hxy
    have a2 : z x * (-q1 x / q0 x) ≤ z y * (-q1 y / q0 y) :=
      mul_le_mul (s.zmono x y hx hxy) (B.rate x y hxy) (B.rate_pos hx) (s.zpos (hx.trans hxy))
    linarith

lemma Flat.neg {f : ℝ → ℝ} (h : Flat f) : Flat fun x => -f x := by
  have := (Flat.const (-1)).mul h
  simpa only [neg_one_mul] using this

lemma Flat.of {f g : ℝ → ℝ} (h : Flat f) (e : ∀ x, g x = f x) : Flat g := by rwa [funext e]

/-- Boundedness of polynomials. -/
macro "flat" : tactic => `(tactic| repeat (first
  | assumption
  | exact Flat.const _
  | apply Flat.sub
  | apply Flat.add
  | apply Flat.neg
  | apply Flat.mul
  | apply Flat.pow))

/-- The weights that occur in the proof are bounded. -/
structure Site.Trios (b0 b1 z U : ℝ → ℝ) : Prop where
  tN : Trio (fun x => 4 * b1 x ^ 2 * (2 * z x ^ 2 - U x - b1 x) ^ 2 -
      48 * z x ^ 2 * b1 x ^ 3 + 6 * b1 x ^ 4) (fun _ => 0) fun _ => 0
  tA : Trio (fun x => b1 x ^ 2 * (2 * z x ^ 2 - b1 x)) (fun _ => 0) fun _ => 0
  tU : Trio (fun x => b1 x ^ 2 * U x) (fun _ => 0) fun _ => 0
  tX1 : Trio (fun x => 1 / 2 * (z x - b0 x) ^ 2 * b1 x ^ 2 * (2 * z x ^ 2 - b1 x))
      (fun x => -(z x - b0 x) * b1 x ^ 2 * (2 * z x ^ 2 - b1 x))
      (fun x => 1 / 2 * b1 x ^ 2 * (2 * z x ^ 2 - b1 x))
  tX2 : Trio (fun x => 1 / 2 * (z x - b0 x) ^ 2 * b1 x ^ 2)
      (fun x => -(z x - b0 x) * b1 x ^ 2) (fun x => 1 / 2 * b1 x ^ 2)
  tY1 : Trio (fun x => b1 x ^ 2 * ((2 * z x ^ 2 - b1 x) * (1 / 2 * z x ^ 2 + 1 / 2 * b1 x)))
      (fun _ => 0) (fun _ => 0)
  tY2 : Trio (fun x => b1 x ^ 2 * (1 / 2 * z x ^ 2 + 1 / 2 * b1 x))
      (fun _ => 0) (fun _ => 0)
  tZ1 : Trio (fun x => b1 x * (U x - z x * (2 * z x - b0 x)) *
      (b1 x * (2 * U x - b1 x - z x ^ 2))) (fun x => z x * b1 x * (b1 x * (2 * U x - b1 x -
        z x ^ 2))) (fun _ => 0)
  tZ2 : Trio (fun x => b1 x * (b1 x * (2 * U x - b1 x - z x ^ 2)))
      (fun _ => 0) (fun _ => 0)
  tL : Trio (fun x => b1 x * (b1 x * (U x - z x * (2 * z x - b0 x)))) (fun x => b1 x * (b1 x *
      z x)) (fun _ => 0)
  tM : Trio (fun x => b1 x ^ 2) (fun _ => 0) fun _ => 0

lemma Site.trios (s : Site P b0 b1 z U V) : Site.Trios b0 b1 z U := by
  have F0 := s.f0
  have F1 := s.f1
  have Fz := s.fz
  have Fu := s.fu
  have Z : Flat fun _ => (0 : ℝ) := Flat.const 0
  -- the bounded weights
  have tΦ : Flat fun x => b1 x ^ 2 * (2 * z x ^ 2 - b1 x) := by flat
  have tκ : Flat fun x => 1 / 2 * (z x - b0 x) ^ 2 * b1 x ^ 2 := by flat
  have tκ1 : Flat fun x => -(z x - b0 x) * b1 x ^ 2 := by flat
  have tκ2 : Flat fun x => 1 / 2 * b1 x ^ 2 := by flat
  have fΦ : Flat fun x => 2 * z x ^ 2 - b1 x := by flat
  have fS2 : Flat fun x => 1 / 2 * z x ^ 2 + 1 / 2 * b1 x := by flat
  have fUu : Flat fun x => b1 x ^ 2 * U x :=
    (F1.mul Fu).of fun x => by ring
  have fS1 : Flat fun x => b1 x * (2 * U x - b1 x - z x ^ 2) := by
    have : Flat fun x => 2 * (b1 x * U x) - b1 x ^ 2 - b1 x * z x ^ 2 := by flat
    exact this.of fun x => by ring
  have fL : Flat fun x => b1 x * (U x - z x * (2 * z x - b0 x)) := by
    have : Flat fun x => b1 x * U x - b1 x * (z x * (2 * z x - b0 x)) := by flat
    exact this.of fun x => by ring
  have fN : Flat fun x => 4 * b1 x ^ 2 * (2 * z x ^ 2 - U x - b1 x) ^ 2 -
      48 * z x ^ 2 * b1 x ^ 3 + 6 * b1 x ^ 4 := by
    have : Flat fun x => 4 * (2 * b1 x * z x ^ 2 - b1 x * U x - b1 x ^ 2) ^ 2 -
      48 * z x ^ 2 * b1 x ^ 3 + 6 * b1 x ^ 4 := by flat
    exact this.of fun x => by ring
  exact {
    tN := ⟨fN, Z, Z⟩
    tA := ⟨tΦ, Z, Z⟩
    tU := ⟨fUu, Z, Z⟩
    tX1 := ⟨tκ.mul fΦ, tκ1.mul fΦ, tκ2.mul fΦ⟩
    tX2 := ⟨tκ, tκ1, tκ2⟩
    tY1 := ⟨(F1.pow 2).mul (fΦ.mul fS2), Z, Z⟩
    tY2 := ⟨(F1.pow 2).mul fS2, Z, Z⟩
    tZ1 := ⟨fL.mul fS1, (Fz.mul F1).mul fS1, Z⟩
    tZ2 := ⟨F1.mul fS1, Z, Z⟩
    tL := ⟨F1.mul fL, F1.mul (F1.mul Fz), Z⟩
    tM := ⟨F1.pow 2, Z, Z⟩ }

lemma Site.first (B : Bell q0 q1 q2) (s : Site P b0 b1 z U V) :
    s.trios.tX1.val q0 q1 q2 P + s.trios.tY1.val q0 q1 q2 P +
      s.trios.tZ1.val q0 q1 q2 P = 1 / 2 * s.trios.tN.val q0 q1 q2 P := by
  have t := s.trios
  have F0 := s.f0
  have F1 := s.f1
  have Fz := s.fz
  have Fu := s.fu
  have Fv := s.fv
  have Z : Flat fun _ => (0 : ℝ) := Flat.const 0
  have fS1 : Flat fun x => b1 x * (2 * U x - b1 x - z x ^ 2) := by
    have : Flat fun x => 2 * (b1 x * U x) - b1 x ^ 2 - b1 x * z x ^ 2 := by flat
    exact this.of fun x => by ring
  -- derivatives
  have dW : ∀ x, HasDerivAt (fun x => b1 x ^ 2) (-4 * z x * b1 x ^ 2) x := fun x =>
    ((s.d1 x).pow 2).congr_deriv (by simp; ring)
  have dΦ : ∀ x, HasDerivAt (fun x => 2 * z x ^ 2 - b1 x) (4 * z x * U x + 6 * z x * b1 x) x :=
    fun x => ((((s.dz x).pow 2).const_mul 2).sub (s.d1 x)).congr_deriv (by simp; ring)
  have dκ : ∀ x, HasDerivAt (fun x => z x - b0 x) (U x) x := fun x =>
    ((s.dz x).sub (s.d0 x)).congr_deriv (by ring)
  have dS1 : ∀ x, HasDerivAt (fun x => 2 * U x - b1 x - z x ^ 2) (2 * (V x - z x * U x)) x :=
    fun x => ((((s.dU x).const_mul 2).sub (s.d1 x)).sub ((s.dz x).pow 2)).congr_deriv (by
      simp; ring)
  -- first group: `h = b1 ^ 2 * Φ / 2`
  have dh : ∀ x, HasDerivAt (fun x => 1 / 2 * b1 x ^ 2 * (2 * z x ^ 2 - b1 x))
      (b1 x ^ 2 * (z x * (5 * b1 x + 2 * U x - 4 * z x ^ 2))) x := fun x =>
    (((dW x).const_mul (1 / 2)).mul (dΦ x)).congr_deriv (by ring)
  have dh' : ∀ x, HasDerivAt (fun x => b1 x ^ 2 * (z x * (5 * b1 x + 2 * U x - 4 * z x ^ 2)))
      (b1 x ^ 2 * (-4 * z x ^ 2 * (5 * b1 x + 2 * U x - 4 * z x ^ 2) + (U x + b1 x) *
        (5 * b1 x + 2 * U x - 4 * z x ^ 2) + z x * (-10 * z x * b1 x + 2 * V x -
          8 * z x * (U x + b1 x)))) x := fun x =>
    ((dW x).mul ((s.dz x).mul ((((s.d1 x).const_mul 5).add ((s.dU x).const_mul 2)).sub
      (((s.dz x).pow 2).const_mul 4)))).congr_deriv (by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; simp; ring)
  have fh' : Flat fun x => b1 x ^ 2 * (z x * (5 * b1 x + 2 * U x - 4 * z x ^ 2)) := by
    have : Flat fun x => b1 x * (z x * (5 * b1 x ^ 2 + 2 * (b1 x * U x) - 4 * b1 x * z x ^ 2)) := by
      flat
    exact this.of fun x => by ring
  have fh'' : Flat fun x => b1 x ^ 2 * (-4 * z x ^ 2 * (5 * b1 x + 2 * U x - 4 * z x ^ 2) +
      (U x + b1 x) * (5 * b1 x + 2 * U x - 4 * z x ^ 2) + z x * (-10 * z x * b1 x + 2 * V x -
        8 * z x * (U x + b1 x))) := by
    have : Flat fun x => b1 x * (-4 * z x ^ 2 * (5 * b1 x ^ 2 + 2 * (b1 x * U x) -
        4 * b1 x * z x ^ 2)) + (b1 x * U x + b1 x ^ 2) * (5 * b1 x ^ 2 + 2 * (b1 x * U x) -
        4 * b1 x * z x ^ 2) + b1 x * (z x * (-10 * z x * b1 x ^ 2 + 2 * (b1 x * V x) -
        8 * z x * (b1 x * U x + b1 x ^ 2))) := by flat
    exact this.of fun x => by ring
  have p1 := tri_parts2 B s dh dh' t.tX1.2.2 fh' fh''
  have dg : ∀ x, HasDerivAt (fun x => -(z x - b0 x) * b1 x ^ 2 * (2 * z x ^ 2 - b1 x))
      (-(b1 x * U x) * (b1 x * (2 * z x ^ 2 - b1 x)) - 2 * (z x - b0 x) *
        (b1 x ^ 2 * (z x * (5 * b1 x + 2 * U x - 4 * z x ^ 2)))) x := fun x =>
    (((dκ x).neg.mul (dW x)).mul (dΦ x)).congr_deriv (by
      simp only [Pi.neg_apply, Pi.mul_apply]; ring)
  have fg' : Flat fun x => -(b1 x * U x) * (b1 x * (2 * z x ^ 2 - b1 x)) - 2 * (z x - b0 x) *
      (b1 x ^ 2 * (z x * (5 * b1 x + 2 * U x - 4 * z x ^ 2))) := by flat
  have p2 := tri_parts B s dg t.tX1.2.1 fg'
  have dk : ∀ x, HasDerivAt (fun x => z x * b1 x * (b1 x * (2 * U x - b1 x - z x ^ 2)))
      ((b1 x * U x + b1 x ^ 2 - 4 * b1 x * z x ^ 2) * (b1 x * (2 * U x - b1 x - z x ^ 2)) +
        2 * z x * b1 x * (b1 x * V x - z x * (b1 x * U x))) x := fun x =>
    (((s.dz x).mul (s.d1 x)).mul ((s.d1 x).mul (dS1 x))).congr_deriv (by
      simp only [Pi.mul_apply]; ring)
  have fk' : Flat fun x => (b1 x * U x + b1 x ^ 2 - 4 * b1 x * z x ^ 2) * (b1 x * (2 * U x - b1 x -
      z x ^ 2)) + 2 * z x * b1 x * (b1 x * V x - z x * (b1 x * U x)) := by flat
  have p3 := tri_parts B s dk t.tZ1.2.1 fk'
  have t1 : Trio _ (fun _ => 0) (fun x => 1 / 2 * b1 x ^ 2 * (2 * z x ^ 2 - b1 x)) :=
    ⟨((((F1.add (F0.pow 2)).mul t.tX1.2.2).add (((Flat.const 2).mul F0).mul fh')).add fh'').neg, Z,
      t.tX1.2.2⟩
  have t2 : Trio _ _ fun _ => 0 := ⟨(F0.mul t.tX1.2.1).add fg', t.tX1.2.1, Z⟩
  have t3 : Trio _ _ fun _ => 0 := ⟨(F0.mul t.tZ1.2.1).add fk', t.tZ1.2.1, Z⟩
  have w1 : t1.val q0 q1 q2 P = 0 := p1
  have w2 : t2.val q0 q1 q2 P = 0 := p2
  have w3 : t3.val q0 q1 q2 P = 0 := p3
  have idA : t.tX1.val q0 q1 q2 P + 1 * t.tY1.val q0 q1 q2 P + 1 * t.tZ1.val q0 q1 q2 P +
      (-1 / 2) * t.tN.val q0 q1 q2 P + (-1) * t1.val q0 q1 q2 P + (-1) * t2.val q0 q1 q2 P +
      (-1) * t3.val q0 q1 q2 P = 0 := by
    simp only [Trio.val_comb B s.mP]
    exact tri_nil (fun x => by ring) (fun x => by ring) (fun x => by ring)
  rw [w1, w2, w3] at idA
  linarith

lemma Site.second (B : Bell q0 q1 q2) (s : Site P b0 b1 z U V) :
    s.trios.tX2.val q0 q1 q2 P + s.trios.tY2.val q0 q1 q2 P +
      s.trios.tZ2.val q0 q1 q2 P = 2 * s.trios.tA.val q0 q1 q2 P + s.trios.tU.val q0 q1 q2 P := by
  have t := s.trios
  have F0 := s.f0
  have F1 := s.f1
  have Fz := s.fz
  have Fu := s.fu
  have Z : Flat fun _ => (0 : ℝ) := Flat.const 0
  have dW : ∀ x, HasDerivAt (fun x => b1 x ^ 2) (-4 * z x * b1 x ^ 2) x := fun x =>
    ((s.d1 x).pow 2).congr_deriv (by simp; ring)
  have dκ : ∀ x, HasDerivAt (fun x => z x - b0 x) (U x) x := fun x =>
    ((s.dz x).sub (s.d0 x)).congr_deriv (by ring)
  -- second group: `h = b1 ^ 2 / 2`
  have dl : ∀ x, HasDerivAt (fun x => 1 / 2 * b1 x ^ 2) (-2 * z x * b1 x ^ 2) x := fun x =>
    ((dW x).const_mul (1 / 2)).congr_deriv (by ring)
  have dl' : ∀ x, HasDerivAt (fun x => -2 * z x * b1 x ^ 2)
      (-2 * b1 x * (b1 x * U x) - 2 * b1 x ^ 3 + 8 * z x ^ 2 * b1 x ^ 2) x := fun x =>
    (((s.dz x).const_mul (-2)).mul (dW x)).congr_deriv (by ring)
  have p4 := tri_parts2 B s dl dl' t.tX2.2.2 (by flat) (by flat)
  have dn : ∀ x, HasDerivAt (fun x => -(z x - b0 x) * b1 x ^ 2)
      (-(b1 x * (b1 x * U x)) + 4 * (z x - b0 x) * z x * b1 x ^ 2) x := fun x =>
    ((dκ x).neg.mul (dW x)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have p5 := tri_parts B s dn t.tX2.2.1 (by flat)
  have t4 : Trio (fun x => -((b1 x + b0 x ^ 2) * (1 / 2 * b1 x ^ 2) + 2 * b0 x *
    (-2 * z x * b1 x ^ 2) + (-2 * b1 x * (b1 x * U x) - 2 * b1 x ^ 3 + 8 * z x ^ 2 * b1 x ^ 2)))
      (fun _ => 0) (fun x => 1 / 2 * b1 x ^ 2) := ⟨by flat, Z, t.tX2.2.2⟩
  have t5 : Trio (fun x => b0 x * (-(z x - b0 x) * b1 x ^ 2) + (-(b1 x * (b1 x * U x)) +
    4 * (z x - b0 x) * z x * b1 x ^ 2)) _ fun _ => 0 := ⟨by flat, t.tX2.2.1, Z⟩
  have w4 : t4.val q0 q1 q2 P = 0 := p4
  have w5 : t5.val q0 q1 q2 P = 0 := p5
  have idB : t.tX2.val q0 q1 q2 P + 1 * t.tY2.val q0 q1 q2 P + 1 * t.tZ2.val q0 q1 q2 P +
      (-2) * t.tA.val q0 q1 q2 P + (-1) * t.tU.val q0 q1 q2 P + (-1) * t4.val q0 q1 q2 P +
      (-1) * t5.val q0 q1 q2 P = 0 := by
    simp only [Trio.val_comb B s.mP]
    exact tri_nil (fun x => by ring) (fun x => by ring) (fun x => by ring)
  rw [w4, w5] at idB
  linarith

lemma Site.third (B : Bell q0 q1 q2) (s : Site P b0 b1 z U V) :
    s.trios.tL.val q0 q1 q2 P = s.trios.tA.val q0 q1 q2 P := by
  have t := s.trios
  have F0 := s.f0
  have F1 := s.f1
  have Fz := s.fz
  have Fu := s.fu
  have Z : Flat fun _ => (0 : ℝ) := Flat.const 0
  have dm : ∀ x, HasDerivAt (fun x => b1 x * (b1 x * z x))
      (b1 x * (b1 x * U x) + b1 x ^ 3 - 4 * z x ^ 2 * b1 x ^ 2) x := fun x =>
    ((s.d1 x).mul ((s.d1 x).mul (s.dz x))).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have p6 := tri_parts B s dm t.tL.2.1 (by flat)
  have t6 : Trio (fun x => b0 x * (b1 x * (b1 x * z x)) + (b1 x * (b1 x * U x) + b1 x ^ 3 -
    4 * z x ^ 2 * b1 x ^ 2)) _ fun _ => 0 := ⟨by flat, t.tL.2.1, Z⟩
  have w6 : t6.val q0 q1 q2 P = 0 := p6
  have idC : t.tL.val q0 q1 q2 P + (-1) * t.tA.val q0 q1 q2 P + (-1) * t6.val q0 q1 q2 P = 0 := by
    simp only [Trio.val_comb B s.mP]
    exact tri_nil (fun x => by ring) (fun x => by ring) (fun x => by ring)
  rw [w6] at idC
  linarith

/-- **The curvature inequality at one time.** -/
theorem Site.main (B : Bell q0 q1 q2) (s : Site P b0 b1 z U V)
    (hA : 0 ≤ ∫ x, q0 x * (P x * (b1 x ^ 2 * (2 * z x ^ 2 - b1 x)))) :
    6 * (∫ x, q0 x * (P x * (b1 x ^ 2 * (2 * z x ^ 2 - b1 x)))) ^ 2 ≤
      (∫ x, q0 x * (P x * b1 x ^ 2)) * ∫ x, q0 x * (P x * (4 * b1 x ^ 2 *
        (2 * z x ^ 2 - U x - b1 x) ^ 2 - 48 * z x ^ 2 * b1 x ^ 3 + 6 * b1 x ^ 4)) := by
  have t := s.trios
  have one : ∀ g : ℝ → ℝ, ∫ x, q0 x * (P x * g x) =
      tri q0 q1 q2 P g (fun _ => 0) fun _ => 0 := fun g => by simp [tri]
  have idA := s.first B
  have idB := s.second B
  have idC := s.third B
  -- the four comparisons
  set w : ℝ → ℝ := fun x => q0 x * (P x * b1 x ^ 2)
  have w0 : ∀ x, 0 ≤ w x := fun x =>
    mul_nonneg (B.pos x).le (mul_nonneg (s.pos x).le (sq_nonneg _))
  have qn : ∀ x, q0 x ≠ 0 := fun x => (B.pos x).ne'
  have hint : ∀ {g0 g1 g2 : ℝ → ℝ} (a : Trio g0 g1 g2) (f : ℝ → ℝ), (∀ x, w x * f x =
      q0 x * (P x * g0 x) + q1 x * (P x * g1 x) + q2 x * (P x * g2 x)) →
      Integrable (fun x => w x * f x) ∧ ∫ x, w x * f x = a.val q0 q1 q2 P := fun a f e => by
    rw [funext e]
    exact ⟨tri_int B s.mP a.1 a.2.1 a.2.2, rfl⟩
  obtain ⟨iM, eM⟩ := hint t.tM (fun _ => 1) fun x => by simp only [w]; ring
  obtain ⟨iA, eA⟩ := hint t.tA (fun x => 2 * z x ^ 2 - b1 x) fun x => by simp only [w]; ring
  obtain ⟨iX1, eX1⟩ := hint t.tX1 (fun x => (2 * z x ^ 2 - b1 x) * (1 / 2 * (q2 x / q0 x) +
    -q1 x / q0 x * (z x - b0 x) + 1 / 2 * (z x - b0 x) ^ 2)) fun x => by
      have := qn x
      simp only [w]; field_simp; ring
  obtain ⟨iX2, eX2⟩ := hint t.tX2 (fun x => 1 / 2 * (q2 x / q0 x) +
    -q1 x / q0 x * (z x - b0 x) + 1 / 2 * (z x - b0 x) ^ 2) fun x => by
      have := qn x
      simp only [w]; field_simp; ring
  obtain ⟨iY1, eY1⟩ := hint t.tY1 (fun x => (2 * z x ^ 2 - b1 x) * (1 / 2 * z x ^ 2 + 1 / 2 * b1 x))
    fun x => by simp only [w]; ring
  obtain ⟨iY2, eY2⟩ := hint t.tY2 (fun x => 1 / 2 * z x ^ 2 + 1 / 2 * b1 x)
    fun x => by simp only [w]; ring
  obtain ⟨iZ1, eZ1⟩ := hint t.tZ1 (fun x => -(U x - z x * (-q1 x / q0 x + 2 * z x - b0 x)) *
    -(2 * U x - b1 x - z x ^ 2)) fun x => by
      have := qn x
      simp only [w]; field_simp; ring
  obtain ⟨iZ2, eZ2⟩ := hint t.tZ2 (fun x => 2 * U x - b1 x - z x ^ 2) fun x => by simp only [w]; ring
  obtain ⟨iL, eL⟩ := hint t.tL (fun x => U x - z x * (-q1 x / q0 x + 2 * z x - b0 x)) fun x => by
      have := qn x
      simp only [w]; field_simp; ring
  obtain ⟨iU, eU⟩ := hint t.tU U fun x => by simp only [w]; ring
  have iw : Integrable w := by simpa only [mul_one] using iM
  have ew : ∫ x, w x = t.tM.val q0 q1 q2 P := by simpa only [mul_one] using eM
  have c1 := cheb w0 (s.phi.both (s.g1 B)) iw iA iX2 iX1
  have c2 := cheb w0 (s.phi.both s.s2) iw iA iY2 iY1
  have nn : ∀ f : ℝ → ℝ, ∫ x, w x * -f x = -∫ x, w x * f x := fun f => by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have ni : ∀ f : ℝ → ℝ, Integrable (fun x => w x * f x) → Integrable fun x => w x * -f x :=
    fun f hf => hf.neg.congr (Eventually.of_forall fun x => by simp only [Pi.neg_apply]; ring)
  have c3 := cheb w0 ((s.ell B).both s.s1) iw (ni _ iL) (ni _ iZ2) iZ1
  rw [nn, nn, eL, eZ2, eZ1, ew] at c3
  rw [eA, eX2, eX1, ew] at c1
  rw [eA, eY2, eY1, ew] at c2
  have c4 : t.tL.val q0 q1 q2 P ≤ t.tU.val q0 q1 q2 P := by
    rw [← eL, ← eU]
    refine integral_mono iL iU fun x => mul_le_mul_of_nonneg_left ?_ (w0 x)
    have up := up_of (f := fun x => z x * (-q1 x / q0 x + 2 * z x - b0 x)) (fun x => by
      rw [s.oz, s.o0, B.even, B.odd]; ring) (fun x y hx hxy => mul_le_mul (s.zmono x y hx hxy) (by
        have a1 := B.rate x y hxy
        have a2 := s.kmono x y hx hxy
        have a3 := s.zmono x y hx hxy
        linarith) (by
        have a1 := B.rate_pos hx
        have a2 := s.kpos hx
        have a3 := s.zpos hx
        linarith) (s.zpos (hx.trans hxy)))
    have := up 0 x (by simp)
    simp only [s.z0, zero_mul] at this
    linarith
  have fin1 : ∫ x, q0 x * (P x * (b1 x ^ 2 * (2 * z x ^ 2 - b1 x))) = t.tA.val q0 q1 q2 P := one _
  have fin2 : ∫ x, q0 x * (P x * (4 * b1 x ^ 2 * (2 * z x ^ 2 - U x - b1 x) ^ 2 -
    48 * z x ^ 2 * b1 x ^ 3 + 6 * b1 x ^ 4)) = t.tN.val q0 q1 q2 P := one _
  rw [fin1] at hA
  rw [fin1, fin2]
  change _ ≤ (∫ x, w x) * _
  rw [ew]
  generalize t.tA.val q0 q1 q2 P = A at *
  generalize t.tM.val q0 q1 q2 P = M at *
  generalize t.tN.val q0 q1 q2 P = N at *
  generalize t.tX1.val q0 q1 q2 P = X1 at *
  generalize t.tX2.val q0 q1 q2 P = X2 at *
  generalize t.tY1.val q0 q1 q2 P = Y1 at *
  generalize t.tY2.val q0 q1 q2 P = Y2 at *
  generalize t.tZ1.val q0 q1 q2 P = Z1 at *
  generalize t.tZ2.val q0 q1 q2 P = Z2 at *
  generalize t.tL.val q0 q1 q2 P = L at *
  generalize t.tU.val q0 q1 q2 P = E at *
  have hL : L = A := by linarith
  subst hL
  have e1 : M * N = 2 * (M * X1 + M * Y1 + M * Z1) := by
    have : N = 2 * (X1 + Y1 + Z1) := by linarith
    rw [this]; ring
  have e2 : L * X2 + L * Y2 + L * Z2 = L * (2 * L + E) := by
    have : X2 + Y2 + Z2 = 2 * L + E := by linarith
    rw [← this]; ring
  have e3 := mul_le_mul_of_nonneg_left c4 hA
  nlinarith

end site

end GaussianRounds

#print axioms GaussianRounds.Site.main
