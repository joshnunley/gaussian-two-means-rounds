import RoundExist

/-! Merging consecutive steps of equal slope in the mean square slope of the optimal motion. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {f φ g : ℝ → ℝ} {a : ℝ}

lemma heat_none (f : ℝ → ℝ) : heat 0 f = f := by
  ext x
  have : gau 0 = Measure.dirac 0 := gaussianReal_zero_var 0
  unfold heat; rw [this]; simp

lemma tilt_none (f φ : ℝ → ℝ) : tilt a 0 f φ = φ := by
  ext x
  unfold tilt
  rw [heat_none, heat_none, mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one]

lemma tilt_flat (d : ℝ≥0) (f φ : ℝ → ℝ) : tilt 0 d f φ = heat d φ := by
  ext x; simp [tilt, heat_const]

lemma exp_back' (hf : Short f) (a : ℝ) (d : ℝ≥0) (x : ℝ) :
    Real.exp (a * back a d f x) = heat d (fun y => Real.exp (a * f y)) x := by
  rcases eq_or_ne a 0 with h | h
  · subst h; simp [heat_const]
  · exact exp_back h hf d x

/-- Tilted averages over consecutive steps of equal slope combine. -/
lemma tilt_tilt (hf : Short f) (hφ : Mild φ) (a : ℝ) (b c : ℝ≥0) :
    tilt a b (back a c f) (tilt a c f φ) = tilt a (b + c) f φ := by
  ext x
  have e1 : ∀ y, tilt a c f φ y * Real.exp (a * back a c f y) =
      heat c (fun y => φ y * Real.exp (a * f y)) y := fun y => by
    rw [exp_back' hf, tilt, div_mul_cancel₀ _ (heat_exp_pos hf a c y).ne']
  have e2 : ∀ y, Real.exp (a * back a c f y) = heat c (fun y => Real.exp (a * f y)) y :=
    fun y => exp_back' hf a c y
  have h1 : tilt a b (back a c f) (tilt a c f φ) x =
      heat b (heat c fun y => φ y * Real.exp (a * f y)) x /
        heat b (heat c fun y => Real.exp (a * f y)) x := by
    rw [tilt, funext e1, funext e2]
  rw [h1, heat_heat (hφ.mul (hf.exp a)), heat_heat (hf.exp a), tilt]

lemma pull_merge (hf : Short f) (hφ : Mild φ) {b : ℝ≥0} (n : ℕ) : ∀ k,
    (∀ i, k ≤ i → i < k + n → l i = a ∧ d i = b) →
    pull l d f φ k n = tilt a (n * b) f φ := by
  induction n with
  | zero => intro k _; simp [pull, tilt_none]
  | succ n ih =>
    intro k hk
    have h1 : ∀ i, k + 1 ≤ i → i < k + 1 + n → l i = a ∧ d i = b := fun i a b =>
      hk i (by omega) (by omega)
    rw [pull_succ, ih (k + 1) h1, run_merge hf n (k + 1) h1, (hk k le_rfl (by omega)).1,
      (hk k le_rfl (by omega)).2, tilt_tilt hf hφ]
    congr 1; push_cast; ring

lemma run_shift (j n : ℕ) : ∀ k, run l d f (j + k) n =
    run (fun i => l (j + i)) (fun i => d (j + i)) f k n := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro k; rw [run_succ, run_succ, add_assoc, ih]

lemma pull_shift (j n : ℕ) : ∀ k, pull l d f φ (j + k) n =
    pull (fun i => l (j + i)) (fun i => d (j + i)) f φ k n := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro k; rw [pull_succ, pull_succ, add_assoc, ih, run_shift]

/-- Mean square slope of the optimal motion at time `s` inside an interval of length `D` on which
the slope is `m`, after `k` earlier steps `l, d` from zero. Here `F` is the value at the end of the
interval and `V` is its derivative. -/
def inner (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (k : ℕ) (m : ℝ) (D : ℝ≥0) (F V : ℝ → ℝ) (s : ℝ≥0) : ℝ :=
  pull l d (back m D F) (tilt m s (back m (D - s) F) fun x => tilt m (D - s) F V x ^ 2) 0 k 0

theorem chain_inner (hl : ∀ k, 0 ≤ l k) {K k J j : ℕ} (hK : 0 < K) (hkJ : k + J ≤ K) (hj : j ≤ J)
    {m : ℝ} (hm : ∀ i, k ≤ i → i < k + J → l i = m) :
    chain l K (k + j) = inner l (mesh K) k m (J * (1 / K))
      (run (fun i => l (k + J + i)) (mesh K) (fun x => |x|) 0 (K - (k + J)))
      (pull (fun i => l (k + J + i)) (mesh K) (fun x => |x|) sgn 0 (K - (k + J))) (j * (1 / K)) := by
  have sF := run_shift (l := l) (d := mesh K) (f := fun x => |x|) (k + J) (K - (k + J)) 0
  have sV := pull_shift (l := l) (d := mesh K) (f := fun x => |x|) (φ := sgn) (k + J) (K - (k + J)) 0
  rw [add_zero] at sF sV
  rw [← sF, ← sV]
  set F := run l (mesh K) (fun x => |x|) (k + J) (K - (k + J))
  set V := pull l (mesh K) (fun x => |x|) sgn (k + J) (K - (k + J))
  have nF : Nice F V := run_nice hl (mesh_ne hK) nice_abs _ _
  have e0 : K - (k + j) = (J - j) + (K - (k + J)) := by omega
  have e1 : k + j + (J - j) = k + J := by omega
  have hc : ∀ i, k + j ≤ i → i < k + j + (J - j) → l i = m ∧ mesh K i = 1 / (K : ℝ≥0) :=
    fun i a b => ⟨hm i (by omega) (by omega), rfl⟩
  have hc' : ∀ i, k ≤ i → i < k + j → l i = m ∧ mesh K i = 1 / (K : ℝ≥0) :=
    fun i a b => ⟨hm i a (by omega), rfl⟩
  have rL : Walk.left l (mesh K) (k + j) (K - (k + j)) = back m ((J - j : ℕ) * (1 / K)) F := by
    change run l (mesh K) (fun x => |x|) (k + j) (K - (k + j)) = _
    rw [e0, run_add, e1, run_merge nF.short _ _ hc]
  have rV : pull l (mesh K) (fun x => |x|) sgn (k + j) (K - (k + j)) =
      tilt m ((J - j : ℕ) * (1 / K)) F V := by
    rw [e0, pull_add, e1, pull_merge nF.short nF.mild _ _ hc]
  have hm0 : ∀ i, i < J → 0 ≤ m := fun i hi => by rw [← hm (k + i) (by omega) (by omega)]; exact hl _
  have nB : Nice (back m ((J - j : ℕ) * (1 / K)) F) (tilt m ((J - j : ℕ) * (1 / K)) F V) := by
    rcases Nat.eq_zero_or_pos (J - j) with h | h
    · rw [h, Nat.cast_zero, zero_mul, back_zero, tilt_none]; exact nF
    · exact (back_fine (hm0 0 (by omega)) (mul_ne_zero (by exact_mod_cast h.ne')
        (mesh_ne hK 0)) nF).toNice
  have es : ((J : ℝ≥0) * (1 / K) - j * (1 / K)) = (J - j : ℕ) * (1 / K) := by
    rw [← tsub_mul, Nat.cast_tsub]
  unfold inner chain
  rw [rL, rV, pull_add, zero_add, run_merge nB.short _ _ hc', pull_merge nB.short nB.mild.sq _ _ hc',
    back_back _ nF.short, es]
  congr 2
  rw [← add_mul, ← Nat.cast_add]; congr 2; omega

/-- Two averaging steps applied to a square. -/
lemma heat_var (hm : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (b : ℝ≥0) (x : ℝ) :
    2 * heat b (fun y => heat b g y ^ 2) x ≤
      heat b (heat b g) x ^ 2 + heat b (heat b fun y => g y ^ 2) x := by
  have mg : Mild g := .bdd hm hC
  set h := heat b g with hh
  have hhC : ∀ y, |h y| ≤ C := fun y => by
    have := tilt_abs (l := 0) (d := b) (f := fun _ => 0) (Lip.short (L := 0) fun x y => by simp) mg hC y
    rwa [tilt_flat] at this
  have hhm : Measurable h := by
    have hu : StronglyMeasurable (Function.uncurry fun (y z : ℝ) => g (y + z)) :=
      (hm.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
    exact (hu.integral_prod_right' (ν := gau b)).measurable
  have mh : Mild h := .bdd hhm hhC
  have mh2 : Mild (heat b h) := .bdd (by
    have hu : StronglyMeasurable (Function.uncurry fun (y z : ℝ) => h (y + z)) :=
      (hhm.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
    exact (hu.integral_prod_right' (ν := gau b)).measurable) (A := C) fun y => by
      have := tilt_abs (l := 0) (d := b) (f := fun _ => 0) (Lip.short (L := 0) fun x y => by simp) mh hhC y
      rwa [tilt_flat] at this
  set c := heat b h x with hc
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- the exchange of the two averages
  have sw : ∫ w, ∫ z, g (x + w + z) * h (x + z) ∂(gau b) ∂(gau b) = ∫ z, h (x + z) ^ 2 ∂(gau b) := by
    have i : Integrable (Function.uncurry fun w z => g (x + w + z) * h (x + z))
        ((gau b).prod (gau b)) := by
      refine Integrable.of_bound (C := C * C) ?_ (Eventually.of_forall fun p => ?_)
      · exact ((hm.comp ((measurable_const.add measurable_fst).add measurable_snd)).mul
          (hhm.comp (measurable_const.add measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Function.uncurry, abs_mul]
        exact mul_le_mul (hC _) (hhC _) (abs_nonneg _) C0
    rw [integral_integral_swap i]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [integral_mul_const, pow_two]
    congr 1
    rw [hh, heat]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only; congr 1; ring
  -- nonnegative variance for each second increment
  have key : ∀ w, (h (x + w) - c) ^ 2 ≤ heat b (fun y => g y ^ 2) (x + w) -
      2 * (∫ z, g (x + w + z) * h (x + z) ∂(gau b)) + ∫ z, h (x + z) ^ 2 ∂(gau b) := by
    intro w
    set p := h (x + w) - c
    have i1 : Integrable (fun z => g (x + w + z)) (gau b) := mg.int_shift b (x + w)
    have i2 : Integrable (fun z => h (x + z)) (gau b) := mh.int_shift b x
    have i3 : Integrable (fun z => g (x + w + z) ^ 2) (gau b) := mg.sq.int_shift b (x + w)
    have i4 : Integrable (fun z => h (x + z) ^ 2) (gau b) := mh.sq.int_shift b x
    have i5 : Integrable (fun z => g (x + w + z) * h (x + z)) (gau b) :=
      ((mg.shift (x + w)).mul (mh.shift x)).int b
    have nn : 0 ≤ ∫ z, (g (x + w + z) - h (x + z) - p) ^ 2 ∂(gau b) :=
      integral_nonneg fun z => sq_nonneg _
    have e : ∀ z, (g (x + w + z) - h (x + z) - p) ^ 2 =
        (g (x + w + z) ^ 2 - 2 * (g (x + w + z) * h (x + z)) + h (x + z) ^ 2) -
          2 * p * (g (x + w + z) - h (x + z)) + p ^ 2 := fun z => by ring
    simp only [e] at nn
    have j1 : Integrable (fun z => g (x + w + z) ^ 2 - 2 * (g (x + w + z) * h (x + z))) (gau b) :=
      i3.sub (i5.const_mul 2)
    have j2 : Integrable (fun z => g (x + w + z) ^ 2 - 2 * (g (x + w + z) * h (x + z)) +
      h (x + z) ^ 2) (gau b) := j1.add i4
    have j3 : Integrable (fun z => 2 * p * (g (x + w + z) - h (x + z))) (gau b) :=
      (i1.sub i2).const_mul _
    have j4 : Integrable (fun z => (g (x + w + z) ^ 2 - 2 * (g (x + w + z) * h (x + z)) +
      h (x + z) ^ 2) - 2 * p * (g (x + w + z) - h (x + z))) (gau b) := j2.sub j3
    rw [integral_add j4 (integrable_const _), integral_sub j2 j3, integral_add j1 i4,
      integral_sub i3 (i5.const_mul 2), integral_const_mul, integral_const_mul,
      integral_sub i1 i2] at nn
    simp only [integral_const, probReal_univ, one_smul] at nn
    have e1 : ∫ z, g (x + w + z) ∂(gau b) = h (x + w) := rfl
    have e2 : ∫ z, h (x + z) ∂(gau b) = c := rfl
    have e3 : ∫ z, g (x + w + z) ^ 2 ∂(gau b) = heat b (fun y => g y ^ 2) (x + w) := rfl
    rw [e1, e2, e3] at nn
    change 0 ≤ _ - 2 * p * p + p ^ 2 at nn
    linarith
  have mq : Mild (heat b fun y => g y ^ 2) := .bdd (by
    have hu : StronglyMeasurable (Function.uncurry fun (y z : ℝ) => g (y + z) ^ 2) :=
      ((hm.comp (measurable_fst.add measurable_snd)).pow_const 2).stronglyMeasurable
    exact (hu.integral_prod_right' (ν := gau b)).measurable) (A := C ^ 2) fun y => by
      have := tilt_abs (l := 0) (d := b) (f := fun _ => 0) (Lip.short (L := 0) fun x y => by simp)
        mg.sq (C := C ^ 2) (fun y => by rw [abs_pow]; gcongr; exact hC y) y
      rwa [tilt_flat] at this
  have k1 : Integrable (fun w => heat b (fun y => g y ^ 2) (x + w)) (gau b) := mq.int_shift b x
  have k2 : Integrable (fun w => ∫ z, g (x + w + z) * h (x + z) ∂(gau b)) (gau b) := by
    refine Integrable.of_bound (C := C * C) ?_ (Eventually.of_forall fun w => ?_)
    · have hu : StronglyMeasurable (Function.uncurry fun (w z : ℝ) => g (x + w + z) * h (x + z)) :=
        ((hm.comp ((measurable_const.add measurable_fst).add measurable_snd)).mul
          (hhm.comp (measurable_const.add measurable_snd))).stronglyMeasurable
      exact (hu.integral_prod_right' (ν := gau b)).aestronglyMeasurable
    · have := norm_integral_le_of_norm_le_const (μ := gau b) (f := fun z => g (x + w + z) * h (x + z))
        (C := C * C) (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hC _) (hhC _) (abs_nonneg _) C0)
      simpa using this
  have k3 : Integrable (fun w => (h (x + w) - c) ^ 2) (gau b) :=
    ((mh.shift x).sub (Mild.const c)).sq.int b
  have k4 : Integrable (fun w => heat b (fun y => g y ^ 2) (x + w) -
      2 * (∫ z, g (x + w + z) * h (x + z) ∂(gau b))) (gau b) := k1.sub (k2.const_mul 2)
  have fin := integral_mono k3 (k4.add (integrable_const (∫ z, h (x + z) ^ 2 ∂(gau b)))) key
  simp only [Pi.add_apply] at fin
  rw [integral_add k4 (integrable_const _), integral_sub k1 (k2.const_mul 2), integral_const_mul,
    sw] at fin
  simp only [integral_const, probReal_univ, one_smul] at fin
  have e4 : ∫ w, (h (x + w) - c) ^ 2 ∂(gau b) = (∫ w, h (x + w) ^ 2 ∂(gau b)) - c ^ 2 := by
    have i2 : Integrable (fun z => h (x + z)) (gau b) := mh.int_shift b x
    have i4 : Integrable (fun z => h (x + z) ^ 2) (gau b) := mh.sq.int_shift b x
    have e : ∀ w, (h (x + w) - c) ^ 2 = h (x + w) ^ 2 - 2 * c * h (x + w) + c ^ 2 := fun w => by ring
    simp only [e]
    have j : Integrable (fun w => h (x + w) ^ 2 - 2 * c * h (x + w)) (gau b) := i4.sub (i2.const_mul _)
    rw [integral_add j (integrable_const _), integral_sub i4 (i2.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change _ - 2 * c * c + c ^ 2 = _
    ring
  rw [e4] at fin
  change 2 * ∫ w, h (x + w) ^ 2 ∂(gau b) ≤ c ^ 2 + ∫ w, heat b (fun y => g y ^ 2) (x + w) ∂(gau b)
  linarith

/-- With zero slope before step `k`, mean square slopes grow at least linearly from zero. -/
theorem chain_star (hl : ∀ k, 0 ≤ l k) {K k : ℕ} (hK : 0 < K) (hk : k ≤ K)
    (h0 : ∀ i < k, l i = 0) (hz : chain l K 0 = 0) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) :
    j * chain l K i ≤ i * chain l K j := by
  set b : ℝ≥0 := 1 / K
  set f : ℕ → ℝ → ℝ := fun i => pull l (mesh K) (fun x => |x|) sgn i (K - i) with hf
  have nf : ∀ i, Nice (Walk.left l (mesh K) i (K - i)) (f i) := fun i =>
    run_nice hl (mesh_ne hK) nice_abs _ _
  have fs : ∀ i < k, f i = heat b (f (i + 1)) := fun i hi => by
    have e : K - i = (K - (i + 1)) + 1 := by omega
    simp only [hf]
    rw [e, pull_succ, h0 i hi, tilt_flat]
  have c : ∀ i ≤ k, chain l K i = heat (i * b) (fun x => f i x ^ 2) 0 := fun i hi => by
    unfold chain
    rw [pull_merge (nf i).short (nf i).mild.sq (a := 0) (b := b) i 0 fun j _ hj =>
      ⟨h0 j (by omega), rfl⟩, tilt_flat]
  have inc : ∀ i, i + 2 ≤ k → 2 * chain l K (i + 1) ≤ chain l K i + chain l K (i + 2) := fun i hi => by
    rw [c i (by omega), c (i + 1) (by omega), c (i + 2) hi, fs i (by omega), fs (i + 1) (by omega)]
    set g := f (i + 1 + 1)
    have mg := (nf (i + 1 + 1)).mild
    have bg := (nf (i + 1 + 1)).bdd
    have n1 := nf (i + 1)
    have n0 := nf i
    rw [fs (i + 1) (by omega)] at n1
    rw [fs i (by omega), fs (i + 1) (by omega)] at n0
    have m2 : Mild (heat b fun y => g y ^ 2) := .bdd (tilt_cont (l := 0) (d := b) (mesh_ne hK 0)
      (f := fun _ => 0) (Lip.short (L := 0) fun x y => by simp) mg.sq |>.measurable |> fun h => by
        rwa [tilt_flat] at h) (A := 1) fun y => by
      have := tilt_abs (l := 0) (d := b) (f := fun _ => 0) (Lip.short (L := 0) fun x y => by simp)
        mg.sq (C := 1) (fun y => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (bg y)) y
      rwa [tilt_flat] at this
    have m1 : Mild fun y => heat b g y ^ 2 := n1.mild.sq
    have mh : ∀ {φ : ℝ → ℝ}, Mild φ → (∀ y, |φ y| ≤ 1) → Mild (heat b φ) := fun {φ} h1 h2 =>
      .bdd (tilt_cont (l := 0) (d := b) (mesh_ne hK 0) (f := fun _ => 0)
        (Lip.short (L := 0) fun x y => by simp) h1 |>.measurable |> fun h => by
        rwa [tilt_flat] at h) (A := 1) fun y => by
      have := tilt_abs (l := 0) (d := b) (f := fun _ => 0) (Lip.short (L := 0) fun x y => by simp)
        h1 h2 y
      rwa [tilt_flat] at this
    have b2 : ∀ y, |heat b (fun y => g y ^ 2) y| ≤ 1 := fun y => by
      have := tilt_abs (l := 0) (d := b) (f := fun _ => 0) (Lip.short (L := 0) fun x y => by simp)
        mg.sq (C := 1) (fun y => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (bg y)) y
      rwa [tilt_flat] at this
    have b1 : ∀ y, |heat b g y ^ 2| ≤ 1 := fun y => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (n1.bdd y)
    have e1 : (((i + 1 : ℕ) : ℝ≥0) * b) = i * b + b := by push_cast; ring
    have e2 : (((i + 2 : ℕ) : ℝ≥0) * b) = i * b + (b + b) := by push_cast; ring
    rw [e1, e2, ← heat_heat m1, ← heat_heat (a := i * b) (b := b + b) mg.sq]
    have e3 : heat (b + b) (fun y => g y ^ 2) = heat b (heat b fun y => g y ^ 2) := by
      ext y; rw [heat_heat mg.sq]
    rw [e3, ← heat_smul, ← heat_add n0.mild.sq (mh m2 b2)]
    exact heat_mono ((Mild.const 2).mul (mh m1 b1)) (n0.mild.sq.add (mh m2 b2))
      (fun y => heat_var mg.1 bg b y) 0
  -- discrete convexity from zero
  have key : ∀ j, j + 1 ≤ k → (j + 1 : ℕ) * chain l K j ≤ j * chain l K (j + 1) := by
    intro j
    induction j with
    | zero => intro _; rw [hz]; simp
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := inc j (by omega)
      push_cast at a ⊢
      nlinarith [mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have a := ih (by omega)
    have b := key j hj
    rcases Nat.eq_zero_or_pos j with h | h
    · have hi : i = 0 := by omega
      subst hi; rw [hz]; simp
    · have hj0 : (0 : ℝ) < j := by exact_mod_cast h
      have h1 := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))
      have h2 := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ (i : ℝ))
      refine le_of_mul_le_mul_left ?_ hj0
      calc (j : ℝ) * (((j + 1 : ℕ) : ℝ) * chain l K i) = ((j + 1 : ℕ) : ℝ) * (j * chain l K i) := by ring
        _ ≤ ((j + 1 : ℕ) : ℝ) * (i * chain l K j) := h1
        _ = i * (((j + 1 : ℕ) : ℝ) * chain l K j) := by ring
        _ ≤ i * (j * chain l K (j + 1)) := h2
        _ = _ := by ring

end GaussianRounds

#print axioms GaussianRounds.chain_inner
#print axioms GaussianRounds.chain_star
