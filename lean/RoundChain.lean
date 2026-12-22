import RoundSame
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! Nearly optimal signs predict like the optimal motion: the mean squares of their predictions
follow the tilted chain. A concrete walk is included. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

/-- Uniform steps of length `1 / N`. -/
abbrev mesh (N : ℕ) : ℕ → ℝ≥0 := fun _ => 1 / (N : ℝ≥0)

lemma mesh_ne {N : ℕ} (hN : 0 < N) (k : ℕ) : mesh N k ≠ 0 :=
  div_ne_zero one_ne_zero (by exact_mod_cast hN.ne')

lemma mesh_coe (N k : ℕ) : ((mesh N k : ℝ≥0) : ℝ) = 1 / N := by simp [mesh]

/-- Law of independent Gaussian increments. -/
def space (N : ℕ) (d : ℕ → ℝ≥0) : Measure (Fin N → ℝ) := Measure.pi fun j => gau (d j)

instance (N : ℕ) (d : ℕ → ℝ≥0) : IsProbabilityMeasure (space N d) := by
  unfold space; infer_instance

/-- The walk of the coordinates. -/
def canon (N : ℕ) (d : ℕ → ℝ≥0) : Walk (space N d) N d where
  G k := MeasurableSpace.comap (fun ω => fun i : {i : Fin N // i.1 < k} => ω i) inferInstance
  mono j k hjk := by
    refine Measurable.comap_le ?_
    refine @measurable_pi_lambda _ _ _ (_) _ _ fun i => ?_
    have h : Measurable fun x : {i : Fin N // i.1 < k} → ℝ => x ⟨i.1, i.2.trans_le hjk⟩ :=
      measurable_pi_apply _
    exact h.comp (comap_measurable _)
  le k := Measurable.comap_le (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  g k ω := if h : k < N then ω ⟨k, h⟩ else 0
  gm k hk := by
    simp only [hk, dif_pos]
    have h : Measurable fun x : {i : Fin N // i.1 < k + 1} → ℝ => x ⟨⟨k, hk⟩, k.lt_succ_self⟩ :=
      measurable_pi_apply _
    exact h.comp (comap_measurable _)
  gl k hk := by
    simp only [hk, dif_pos]
    exact (measurePreserving_eval (fun j : Fin N => gau (d j)) ⟨k, hk⟩).map_eq
  gi k hk := by
    simp only [hk, dif_pos]
    have hind : iIndepFun (fun (i : Fin N) (ω : Fin N → ℝ) => ω i) (space N d) :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    have h := hind.indepFun_finset {(⟨k, hk⟩ : Fin N)} (Finset.univ.filter fun i => i.1 < k)
      (by simp) fun i => measurable_pi_apply i
    have m1 : Measurable fun x : ({(⟨k, hk⟩ : Fin N)} : Finset (Fin N)) → ℝ =>
        x ⟨⟨k, hk⟩, by simp⟩ := measurable_pi_apply _
    have m2 : Measurable fun x : (Finset.univ.filter fun i : Fin N => i.1 < k) → ℝ =>
        fun i : {i : Fin N // i.1 < k} => x ⟨i.1, by simpa using i.2⟩ :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have h2 := h.comp m1 m2
    exact h2

variable {l : ℕ → ℝ} {d : ℕ → ℝ≥0} {f φ : ℝ → ℝ}

lemma pull_neg (k n : ℕ) (x : ℝ) : pull l d f (fun y => -φ y) k n x = -pull l d f φ k n x := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
    rw [pull_succ, pull_succ]
    have e : pull l d f (fun y => -φ y) (k + 1) n = fun y => -1 * pull l d f φ (k + 1) n y := by
      ext y; rw [ih]; ring
    rw [e, tilt_smul]; ring

/-- Mean square slope at time `k / K` along the optimal motion with `K` steps. -/
def chain (l : ℕ → ℝ) (K k : ℕ) : ℝ :=
  pull l (mesh K) (Walk.left l (mesh K) k (K - k))
    (fun x => pull l (mesh K) (fun x => |x|) sgn k (K - k) x ^ 2) 0 k 0

lemma Fine.short_sq {f s c : ℝ → ℝ} (h : Fine f s c) : Short fun x => s x ^ 2 := by
  obtain ⟨C, hC⟩ := h.cb
  have hC0 : 0 ≤ C := (h.c0 0).trans (hC 0)
  refine ⟨2 * C, by positivity, fun x y => ?_⟩
  have h1 := h.lipc hC x y
  have h2 : |s x + s y| ≤ 2 := (abs_add_le _ _).trans (by linarith [h.bdd x, h.bdd y])
  have e : s x ^ 2 - s y ^ 2 = (s x + s y) * (s x - s y) := by ring
  rw [e, abs_mul, mul_assoc]
  exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)

/-- **Nearly optimal signs follow the optimal motion** at a fixed time of a fixed grid, uniformly
over refinements. -/
theorem chain_close {K k : ℕ} (hk : k < K) (hl : ∀ k, 0 ≤ l k) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∀ M > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (W : Walk μ (K * M) (mesh (K * M))) (S : Ω → ℝ), W.Sign S →
      run l (mesh K) (fun x => |x|) 0 K 0 - W.worth (fun j => l (j / M)) S ≤ e →
      |W.Gam S (k * M) - chain l K k| ≤ ε := by
  have hK : 0 < K := by omega
  obtain ⟨n, hn⟩ : ∃ n, K = k + (n + 1) := ⟨K - k - 1, by omega⟩
  have hKk : K - k = n + 1 := by omega
  have hF := run_fine (c := 0) hl (mesh_ne hK) nice_abs k n
  obtain ⟨C, hC⟩ := hF.cb
  unfold chain
  rw [hKk]
  set F := Walk.left l (mesh K) k (n + 1) with hFd
  set s := pull l (mesh K) (fun x => |x|) sgn k (n + 1)
  set c := bend l (mesh K) (fun x => |x|) sgn 0 k (n + 1)
  have hC0 : 0 ≤ C := (hF.c0 0).trans (hC 0)
  set Q := ∑ i ∈ Finset.Ico 0 (0 + k), l i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => hl i
  set r := min (1 / (Q + 1)) (ε / (4 * (Q + 1)))
  have hr : 0 < r := by positivity
  set x := ε / (16 * (C + 1))
  have hx : 0 < x := by positivity
  refine ⟨min (r * ε / 4) (x * ε / 16), by positivity, fun M hM Ω _ μ _ W S hS he => ?_⟩
  have he1 := he.trans (min_le_left _ _)
  have he2 := he.trans (min_le_right _ _)
  have hl' : ∀ j, 0 ≤ l (j / M) := fun j => hl _
  have hmesh : (fun j => mesh K (j / M) / M) = mesh (K * M) := by
    ext j; simp [mesh, mul_comm, div_eq_mul_inv]
  have split : ∀ {g : ℝ → ℝ}, Short g → ∀ a b, run (fun j => l (j / M)) (mesh (K * M)) g (a * M)
      (b * M) = run l (mesh K) g a b := fun hg a b => by
    rw [← hmesh]; exact run_split hl hg hM b a
  have hN : k * M + (n + 1) * M = K * M := by rw [← add_mul, hn]
  have eF : Walk.left (fun j => l (j / M)) (mesh (K * M)) (k * M) ((n + 1) * M) = F :=
    split lip_abs.short k (n + 1)
  have e0 : run (fun j => l (j / M)) (mesh (K * M)) (fun x => |x|) 0 (K * M) =
      run l (mesh K) (fun x => |x|) 0 K := by
    have := split lip_abs.short 0 K
    rwa [zero_mul] at this
  set V := run l (mesh K) (fun x => |x|) 0 K 0 with hV
  set Z := W.path (fun j => l (j / M)) 0 (W.pred S) (k * M) with hZ
  have hF' : Fine (Walk.left (fun j => l (j / M)) (mesh (K * M)) (k * M) ((n + 1) * M)) s c := by
    rw [eF]; exact hF
  have a1 := Walk.slope_close hS hl' hN hF' hC hx
  rw [e0, ← hZ, ← hV] at a1
  have hψ := hF.short_sq
  have hb : ∀ y, |s y ^ 2| ≤ 1 := fun y => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hF.bdd y)
  have hZm : Measurable Z := (Walk.path_meas (Walk.pred_control S)
    (by omega : k * M ≤ K * M)).mono (W.le _) le_rfl
  -- law of the path against bounded smooth tests
  have law : ∀ ψ : ℝ → ℝ, Short ψ → (∀ y, |ψ y| ≤ 1) →
      ∫ ω, ψ (Z ω) ∂μ ≤ pull l (mesh K) F ψ 0 k 0 + ε / 2 := by
    intro ψ h1 h2
    have b1 := Walk.law_le (l := fun j => l (j / M)) hS hl' hN h1 (ε := r)
    rw [eF, ← hZ] at b1
    have hg : Short fun y => F y + r * ψ y := by
      obtain ⟨L, h0, h⟩ := hF.short
      obtain ⟨L', h0', h'⟩ := h1
      refine ⟨L + r * L', by positivity, fun x y => ?_⟩
      have e : F x + r * ψ x - (F y + r * ψ y) = (F x - F y) + r * (ψ x - ψ y) := by ring
      rw [e, add_mul, mul_assoc]
      refine (abs_add_le _ _).trans (add_le_add (h x y) ?_)
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (h' x y) hr.le
    have s1 := split hg 0 k
    rw [zero_mul] at s1
    rw [s1] at b1
    have b2 := run_perturb hl (mesh_ne hK) hF.short h1 h2 hr.le k 0 (fun i _ hi => by
      have h3 : l i ≤ Q := Finset.single_le_sum (f := l) (fun i _ => hl i)
        (Finset.mem_Ico.2 ⟨by omega, hi⟩)
      calc l i * r ≤ (Q + 1) * (1 / (Q + 1)) :=
            mul_le_mul (by linarith) (min_le_left _ _) hr.le (by positivity)
        _ = 1 := by field_simp) 0
    have s2 : run l (mesh K) F 0 k 0 = V := by
      have h3 : run l (mesh K) (fun x => |x|) 0 K = run l (mesh K) (fun x => |x|) 0 (k + (n + 1)) :=
        congrArg _ hn
      rw [hV, h3, run_add, zero_add]
    rw [s2] at b2
    have b3 : r ^ 2 * Q ≤ r * (ε / 4) := by
      rw [pow_two, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      calc r * Q ≤ ε / (4 * (Q + 1)) * (Q + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) hQ (by positivity)
        _ = ε / 4 := by field_simp
    have b4 : r * ∫ ω, ψ (Z ω) ∂μ ≤ r * (pull l (mesh K) F ψ 0 k 0 + ε / 2) := by
      have : r * (pull l (mesh K) F ψ 0 k 0 + ε / 2) =
        r * pull l (mesh K) F ψ 0 k 0 + r * (ε / 4) + r * ε / 4 := by ring
      rw [this]; linarith
    exact le_of_mul_le_mul_left b4 hr
  have l1 := law _ hψ hb
  have l2 := law (fun y => -s y ^ 2) (by
    obtain ⟨L, h0, h⟩ := hψ
    exact ⟨L, h0, fun x y => by rw [neg_sub_neg, abs_sub_comm]; exact h x y⟩)
    (fun y => by rw [abs_neg]; exact hb y)
  rw [integral_neg, pull_neg] at l2
  -- the prediction against the slope
  have ms : Measurable fun ω => s (Z ω) := hF.mono.measurable.comp hZm
  have i1 : Integrable (fun ω => s (Z ω)) μ := Integrable.of_bound ms.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => hF.bdd _)
  have i2 : Integrable (fun ω => s (Z ω) ^ 2) μ := Integrable.of_bound
    (ms.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun ω => hb _)
  have i3 := (Walk.pred_i (W := W) S (k * M)).sub i1
  have a2 : |W.Gam S (k * M) - ∫ ω, s (Z ω) ^ 2 ∂μ| ≤
      2 * ∫ ω, |W.pred S (k * M) ω - s (Z ω)| ∂μ := by
    rw [Walk.Gam, ← integral_sub (Walk.pred_sq_i S _) i2, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      ((Walk.pred_sq_i S _).sub i2).abs (i3.abs.const_mul 2) fun ω => ?_)
    have e : W.pred S (k * M) ω ^ 2 - s (Z ω) ^ 2 =
      (W.pred S (k * M) ω + s (Z ω)) * (W.pred S (k * M) ω - s (Z ω)) := by ring
    change |W.pred S (k * M) ω ^ 2 - s (Z ω) ^ 2| ≤ 2 * |W.pred S (k * M) ω - s (Z ω)|
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (abs_add_le _ _).trans (by linarith [Walk.pred_le (W := W) S (k * M) ω, hF.bdd (Z ω)])
  have a3 : ∫ ω, |W.pred S (k * M) ω - s (Z ω)| ∂μ ≤ ε / 4 := by
    have h1 : 2 * C * x ^ 2 ≤ x * (ε / 8) := by
      have : 2 * C * x ≤ ε / 8 := by
        calc 2 * C * x ≤ 2 * (C + 1) * x := by gcongr; linarith
          _ = ε / 8 := by simp only [x]; field_simp; norm_num
      calc _ = x * (2 * C * x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hx.le
    have h2 : x * ∫ ω, |W.pred S (k * M) ω - s (Z ω)| ∂μ ≤ x * (ε / 4) := by
      refine a1.trans ?_
      have : x * (ε / 4) = x * (ε / 8) + 2 * (x * ε / 16) := by ring
      rw [this]; linarith
    exact le_of_mul_le_mul_left h2 hx
  have a4 := abs_le.1 (a2.trans (by linarith : _ ≤ ε / 2))
  rw [abs_le]
  constructor <;> linarith

/-- The same at all times of the grid. -/
theorem chain_close_all {K : ℕ} (hl : ∀ k, 0 ≤ l k) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∀ M > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (W : Walk μ (K * M) (mesh (K * M))) (S : Ω → ℝ), W.Sign S →
      run l (mesh K) (fun x => |x|) 0 K 0 - W.worth (fun j => l (j / M)) S ≤ e →
      ∀ k < K, |W.Gam S (k * M) - chain l K k| ≤ ε := by
  have key : ∀ n ≤ K, ∃ e > 0, ∀ M > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (W : Walk μ (K * M) (mesh (K * M))) (S : Ω → ℝ), W.Sign S →
      run l (mesh K) (fun x => |x|) 0 K 0 - W.worth (fun j => l (j / M)) S ≤ e →
      ∀ k < n, |W.Gam S (k * M) - chain l K k| ≤ ε := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨1, one_pos, fun M _ Ω _ μ _ W S _ _ k hk => absurd hk (by omega)⟩
    | succ n ih =>
      intro hn
      obtain ⟨e, he, h⟩ := ih (by omega)
      obtain ⟨e', he', h'⟩ := chain_close (l := l) (K := K) (k := n) (by omega) hl hε
      refine ⟨min e e', lt_min he he', fun M hM Ω _ μ _ W S hS hg k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
      · exact h M hM W S hS (hg.trans (min_le_left _ _)) k h1
      · subst h1; exact h' M hM W S hS (hg.trans (min_le_right _ _))
  exact key K le_rfl

end GaussianRounds

#print axioms GaussianRounds.canon
#print axioms GaussianRounds.chain_close_all
