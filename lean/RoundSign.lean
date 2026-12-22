import RoundFlow
import RoundTwin
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Final signs of a Gaussian walk, their successive predictions, and the value they collect. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianRounds

namespace Walk
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} {d : ℕ → ℝ≥0}
  (W : Walk μ N d) (l : ℕ → ℝ)

/-- A sign decided by the information after all steps. -/
structure Sign (S : Ω → ℝ) : Prop where
  meas : Measurable[W.G N] S
  val : ∀ ω, S ω = 1 ∨ S ω = -1

/-- Prediction of a sign from the information before step `k`. -/
def pred (S : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := max (-1) (min 1 ((μ[S|W.G k]) ω))

/-- Mean square of the prediction. -/
def Gam (S : Ω → ℝ) (k : ℕ) : ℝ := ∫ ω, W.pred S k ω ^ 2 ∂μ

/-- Sum of the first `k` increments. -/
def pos (k : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range k, W.g i ω

/-- Value collected by a sign. -/
def worth (S : Ω → ℝ) : ℝ :=
  ∫ ω, S ω * W.pos N ω ∂μ + ∑ i ∈ Finset.range N, l i * d i / 2 * W.Gam S i

variable {W l} {S S' : Ω → ℝ} {w : ℕ → Ω → ℝ} {y : ℝ}

lemma Sign.abs (h : W.Sign S) (ω : Ω) : |S ω| = 1 := by rcases h.val ω with e | e <;> simp [e]

lemma Sign.le (h : W.Sign S) (ω : Ω) : |S ω| ≤ 1 := (h.abs ω).le

lemma Sign.sq (h : W.Sign S) (ω : Ω) : S ω ^ 2 = 1 := by rcases h.val ω with e | e <;> simp [e]

lemma Sign.meas' (h : W.Sign S) : Measurable S := h.meas.mono (W.le _) le_rfl

lemma pred_le (S : Ω → ℝ) (k : ℕ) (ω : Ω) : |W.pred S k ω| ≤ 1 := by
  rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma pred_meas (S : Ω → ℝ) (k : ℕ) : Measurable[W.G k] (W.pred S k) := by
  have h : Measurable[W.G k] (μ[S|W.G k]) := stronglyMeasurable_condExp.measurable
  exact Measurable.max measurable_const (Measurable.min measurable_const h)

lemma pred_control (S : Ω → ℝ) : W.Control (W.pred S) :=
  ⟨fun k _ => pred_meas S k, 1, fun k _ ω => pred_le S k ω⟩

lemma path_eq (y : ℝ) (w : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    W.path l y w k ω = y + ∑ i ∈ Finset.range k, l i * d i * w i ω + W.pos k ω := by
  induction k with
  | zero => simp [path, pos]
  | succ k ih => rw [path_succ, ih, pos, pos, Finset.sum_range_succ, Finset.sum_range_succ]; ring

lemma pos_meas {k : ℕ} (hk : k ≤ N) : Measurable[W.G k] (W.pos k) :=
  Finset.measurable_fun_sum _ fun i hi =>
    (W.gm i (by have := Finset.mem_range.1 hi; omega)).mono
      (W.mono (by have := Finset.mem_range.1 hi; omega)) le_rfl

lemma pos_memLp {k : ℕ} (hk : k ≤ N) : MemLp (W.pos k) 2 μ :=
  memLp_finsetSum _ fun i hi => g_memLp (by have := Finset.mem_range.1 hi; omega)

variable [IsProbabilityMeasure μ]

lemma Sign.int (h : W.Sign S) : Integrable S μ :=
  Integrable.of_bound h.meas'.aestronglyMeasurable 1 (Eventually.of_forall h.le)

lemma pred_ae (h : W.Sign S) (k : ℕ) : W.pred S k =ᵐ[μ] μ[S|W.G k] := by
  have h1 := ae_bdd_abs_condExp_of_ae_bdd_abs (m := W.G k) (R := (1 : ℝ)) (f := S) (μ := μ)
    (Eventually.of_forall h.le)
  filter_upwards [h1] with ω hω
  have h2 := abs_le.1 hω
  rw [pred, min_eq_right h2.2, max_eq_right h2.1]

/-- Testing a sign against earlier information. -/
lemma pred_test (h : W.Sign S) {k : ℕ} {ζ : Ω → ℝ} (hm : Measurable[W.G k] ζ) {C : ℝ}
    (hb : ∀ ω, |ζ ω| ≤ C) : ∫ ω, ζ ω * S ω ∂μ = ∫ ω, ζ ω * W.pred S k ω ∂μ := by
  have i1 : Integrable (ζ * S) μ :=
    h.int.bdd_mul (hm.mono (W.le k) le_rfl).aestronglyMeasurable (Eventually.of_forall hb)
  have a := condExp_mul_of_stronglyMeasurable_left (m := W.G k) (μ := μ) hm.stronglyMeasurable
    i1 h.int
  have b := integral_condExp (μ := μ) (f := ζ * S) (W.le k)
  change ∫ ω, (ζ * S) ω ∂μ = _
  rw [← b]
  refine integral_congr_ae ?_
  filter_upwards [a, pred_ae h k] with ω h1 h2
  rw [h1, h2]; rfl

lemma pred_int (S : Ω → ℝ) (k : ℕ) {F : Ω → ℝ} (hF : Integrable F μ) :
    Integrable (fun ω => W.pred S k ω * F ω) μ :=
  mul_int ((pred_meas S k).mono (W.le k) le_rfl) (pred_le S k) hF

lemma pred_i (S : Ω → ℝ) (k : ℕ) : Integrable (W.pred S k) μ := by
  simpa using pred_int (W := W) S k (integrable_const (1 : ℝ))

lemma pred_sq_i (S : Ω → ℝ) (k : ℕ) : Integrable (fun ω => W.pred S k ω ^ 2) μ := by
  simpa [pow_two] using pred_int S k (pred_i (W := W) S k)

lemma Gam_nonneg (S : Ω → ℝ) (k : ℕ) : 0 ≤ W.Gam S k := integral_nonneg fun _ => sq_nonneg _

lemma Gam_le (S : Ω → ℝ) (k : ℕ) : W.Gam S k ≤ 1 := by
  have := integral_mono (pred_sq_i (W := W) S k) (integrable_const (1 : ℝ)) fun ω => by
    simp only; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (pred_le S k ω)
  simpa [Gam] using this

/-- Predictions along the walk have orthogonal increments. -/
lemma pred_diff (h : W.Sign S) {j k : ℕ} (hjk : j ≤ k) :
    ∫ ω, (W.pred S k ω - W.pred S j ω) ^ 2 ∂μ = W.Gam S k - W.Gam S j := by
  have hj := (pred_meas (W := W) S j)
  have hj' := hj.mono (W.mono hjk) le_rfl
  have a1 := pred_test h hj (pred_le S j)
  have a2 := pred_test h hj' (pred_le S j)
  rw [a1] at a2
  have e : ∀ ω, (W.pred S k ω - W.pred S j ω) ^ 2 =
      (W.pred S k ω ^ 2 - 2 * (W.pred S j ω * W.pred S k ω)) + W.pred S j ω * W.pred S j ω :=
    fun ω => by ring
  simp only [e]
  have i1 := pred_sq_i (W := W) S k
  have i2 := (pred_int (W := W) S j (pred_i (W := W) S k)).const_mul 2
  have i3 := pred_int (W := W) S j (pred_i (W := W) S j)
  have i4 : Integrable (fun ω => W.pred S k ω ^ 2 - 2 * (W.pred S j ω * W.pred S k ω)) μ := i1.sub i2
  rw [integral_add i4 i3, integral_sub i1 i2, integral_const_mul, ← a2]
  simp only [Gam, pow_two]; ring

lemma Gam_mono (h : W.Sign S) {j k : ℕ} (hjk : j ≤ k) : W.Gam S j ≤ W.Gam S k := by
  have := pred_diff h hjk
  have h2 : 0 ≤ ∫ ω, (W.pred S k ω - W.pred S j ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  linarith

lemma Gam_end (h : W.Sign S) {k : ℕ} (hm : Measurable[W.G k] S) : W.Gam S k = 1 := by
  have e : ∀ᵐ ω ∂μ, W.pred S k ω ^ 2 = 1 := by
    have := condExp_of_stronglyMeasurable (μ := μ) (W.le k) hm.stronglyMeasurable h.int
    filter_upwards [pred_ae h k] with ω hω
    rw [hω, this, h.sq]
  rw [Gam, integral_congr_ae e]; simp

lemma path_int (hw : W.Control w) {k : ℕ} (hk : k ≤ N) : Integrable (W.path l y w k) μ :=
  (path_memLp hw hk).integrable (by norm_num)

lemma sign_int (h : W.Sign S) {F : Ω → ℝ} (hF : Integrable F μ) :
    Integrable (fun ω => S ω * F ω) μ := mul_int h.meas' h.le hF

/-- A sign tested against a controlled path. -/
lemma sign_path (h : W.Sign S) (hw : W.Control w) :
    ∫ ω, S ω * W.path l 0 w N ω ∂μ = ∫ ω, S ω * W.pos N ω ∂μ +
      ∑ i ∈ Finset.range N, l i * d i * ∫ ω, w i ω * W.pred S i ω ∂μ := by
  obtain ⟨C, hC⟩ := hw.bdd
  have i1 := sign_int h ((pos_memLp (W := W) le_rfl).integrable (by norm_num))
  have i2 : ∀ i ∈ Finset.range N, Integrable (fun ω => l i * d i * (w i ω * S ω)) μ := fun i hi =>
    (((sign_int h ((control_memLp hw (Finset.mem_range.1 hi)).integrable (by norm_num)))).congr
      (Eventually.of_forall fun ω => mul_comm _ _)).const_mul _
  have e : ∀ ω, S ω * W.path l 0 w N ω =
      S ω * W.pos N ω + ∑ i ∈ Finset.range N, l i * d i * (w i ω * S ω) := fun ω => by
    rw [path_eq, zero_add, mul_add, Finset.mul_sum, add_comm]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_add i1 (integrable_finsetSum _ i2), integral_finsetSum _ i2]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [integral_const_mul, pred_test h (hw.meas i hi') (hC i hi')]

/-- Steering by the predictions of a sign collects its value and the loss at the end. -/
theorem worth_eq (h : W.Sign S) : W.reward l (fun x => |x|) 0 (W.pred S) = W.worth l S +
    ∫ ω, (|W.path l 0 (W.pred S) N ω| - S ω * W.path l 0 (W.pred S) N ω) ∂μ := by
  have hw := pred_control (W := W) S
  have i := path_int (l := l) (y := 0) hw le_rfl
  rw [integral_sub i.abs (sign_int h i), sign_path h hw, reward, worth]
  have e : ∑ i ∈ Finset.range N, l i * d i * ∫ ω, W.pred S i ω * W.pred S i ω ∂μ =
      ∑ i ∈ Finset.range N, l i * d i / 2 * W.Gam S i +
        ∑ i ∈ Finset.range N, l i * d i / 2 * ∫ ω, W.pred S i ω ^ 2 ∂μ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Gam, pow_two]; ring
  rw [e]; ring

lemma sign_loss (h : W.Sign S) (x : ℝ) (ω : Ω) : 0 ≤ |x| - S ω * x := by
  have := (le_abs_self (S ω * x))
  rw [abs_mul, h.abs, one_mul] at this
  linarith

/-- The value of a sign is at most the recursion. -/
theorem worth_le (h : W.Sign S) (hl : ∀ k, 0 ≤ l k) :
    W.worth l S ≤ run l d (fun x => |x|) 0 N 0 := by
  have a := reward_le (l := l) (y := 0) (pred_control (W := W) S) hl lip_abs.short
  rw [worth_eq h] at a
  have : 0 ≤ ∫ ω, (|W.path l 0 (W.pred S) N ω| - S ω * W.path l 0 (W.pred S) N ω) ∂μ :=
    integral_nonneg fun ω => sign_loss h _ ω
  linarith

lemma sgn_val (x : ℝ) : sgn x = 1 ∨ sgn x = -1 := by unfold sgn; split_ifs <;> simp

lemma sgn_mul (x : ℝ) : sgn x * x = |x| := by
  unfold sgn; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

lemma sgn_sign {Z : Ω → ℝ} (h : Measurable[W.G N] Z) : W.Sign fun ω => sgn (Z ω) :=
  ⟨nice_abs.mono.measurable.comp h, fun _ => sgn_val _⟩

/-- The sign of a controlled path collects at least the reward of the control. -/
theorem worth_sgn (hl : ∀ k, 0 ≤ l k) (hw : W.Control w) :
    W.reward l (fun x => |x|) 0 w ≤ W.worth l fun ω => sgn (W.path l 0 w N ω) := by
  have h := sgn_sign (path_meas (l := l) (y := 0) hw le_rfl)
  have a := sign_path (l := l) h hw
  simp only [sgn_mul] at a
  rw [reward, a, worth, add_sub_assoc, ← Finset.sum_sub_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have i1 := (control_memLp hw hi').integrable_sq
  have i2 := pred_sq_i (W := W) (fun ω => sgn (W.path l 0 w N ω)) i
  have i3 : Integrable (fun ω => w i ω * W.pred (fun ω => sgn (W.path l 0 w N ω)) i ω) μ :=
    (pred_int _ i ((control_memLp hw hi').integrable (by norm_num))).congr
      (Eventually.of_forall fun ω => mul_comm _ _)
  have b := integral_mono i3 ((i1.add i2).div_const 2) fun ω => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (w i ω - W.pred (fun ω => sgn (W.path l 0 w N ω)) i ω)]
  simp only [Pi.add_apply] at b
  rw [integral_div, integral_add i1 i2] at b
  have : 0 ≤ l i * d i := mul_nonneg (hl i) (d i).2
  have := mul_le_mul_of_nonneg_left b this
  unfold Gam
  linarith

/-- Two signs of nearly optimal value have close final paths. -/
theorem worth_twin (h : W.Sign S) (h' : W.Sign S') (hl : ∀ k, 0 ≤ l k) (t : ℝ) :
    t * ∫ ω, |W.path l 0 (W.pred S) N ω - W.path l 0 (W.pred S') N ω| ∂μ ≤
      2 * run l d (fun x => |x|) 0 N (t * ∑ i ∈ Finset.range N, l i * d i) +
        t ^ 2 * ∑ i ∈ Finset.range N, l i * d i - (W.worth l S + W.worth l S') := by
  have a := twin (W := W) hl (pred_control S) (pred_control S') lip_abs.short (fun x => abs_neg x) t
  rw [worth_eq h, worth_eq h'] at a
  have b : ∀ {S}, W.Sign S →
      0 ≤ ∫ ω, (|W.path l 0 (W.pred S) N ω| - S ω * W.path l 0 (W.pred S) N ω) ∂μ :=
    fun h => integral_nonneg fun ω => sign_loss h _ ω
  linarith [b h, b h']

section local_bounds
variable {k n : ℕ}

/-- Value left at time `k`. -/
abbrev left (l : ℕ → ℝ) (d : ℕ → ℝ≥0) (k n : ℕ) : ℝ → ℝ := run l d (fun x => |x|) k n

/-- The value function along the path of a sign stays within its total loss. -/
theorem left_ge (h : W.Sign S) (hl : ∀ k, 0 ≤ l k) (hk : k + n = N) :
    W.worth l S ≤ ∫ ω, left l d k n (W.path l 0 (W.pred S) k ω) ∂μ -
      ∑ i ∈ Finset.range k, l i * d i / 2 * ∫ ω, W.pred S i ω ^ 2 ∂μ := by
  have hw := pred_control (W := W) S
  have a := verify (l := l) (y := 0) hw hl lip_abs.short n k hk.le (ζ := fun _ => 1)
    measurable_const (by simp) (by simp)
  simp only [one_mul, hk] at a
  have b := worth_eq (l := l) h
  have c : 0 ≤ ∫ ω, (|W.path l 0 (W.pred S) N ω| - S ω * W.path l 0 (W.pred S) N ω) ∂μ :=
    integral_nonneg fun ω => sign_loss h _ ω
  have e := Finset.sum_range_add_sum_Ico
    (fun i => l i * d i / 2 * ∫ ω, W.pred S i ω ^ 2 ∂μ) (by omega : k ≤ N)
  rw [reward, ← e] at b
  linarith

/-- An earlier function of the path averages to at most the perturbed recursion. -/
theorem law_le (h : W.Sign S) (hl : ∀ k, 0 ≤ l k) (hk : k + n = N) {ψ : ℝ → ℝ} (hψ : Short ψ)
    {ε : ℝ} : ε * ∫ ω, ψ (W.path l 0 (W.pred S) k ω) ∂μ ≤
      run l d (fun y => left l d k n y + ε * ψ y) 0 k 0 - W.worth l S := by
  have hw := pred_control (W := W) S
  have hF : Short (left l d k n) := run_short hl d lip_abs.short n k
  have hg : Short fun y => left l d k n y + ε * ψ y := by
    obtain ⟨L, h0, h⟩ := hF
    obtain ⟨L', h0', h'⟩ := hψ
    refine ⟨L + |ε| * L', by positivity, fun x y => ?_⟩
    have e : left l d k n x + ε * ψ x - (left l d k n y + ε * ψ y) =
      (left l d k n x - left l d k n y) + ε * (ψ x - ψ y) := by ring
    rw [e, add_mul, mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add (h x y) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h' x y) (abs_nonneg _)
  have a := verify (l := l) (y := 0) hw hl hg k 0 (by omega) (ζ := fun _ => 1)
    measurable_const (by simp) (by simp)
  simp only [one_mul, zero_add] at a
  have hp := path_memLp (l := l) (y := 0) hw (by omega : k ≤ N)
  rw [integral_add (short_int hF hp) ((short_int hψ hp).const_mul ε), integral_const_mul] at a
  have b := left_ge (l := l) h hl hk
  have e : ∫ ω, run l d (fun y => left l d k n y + ε * ψ y) 0 k (W.path l 0 (W.pred S) 0 ω) ∂μ =
      run l d (fun y => left l d k n y + ε * ψ y) 0 k 0 := by simp [path]
  rw [e, ← Finset.range_eq_Ico] at a
  linarith

/-- The prediction is close to the slope of the value function, tested on earlier events. -/
theorem slope_test (h : W.Sign S) (hl : ∀ k, 0 ≤ l k) (hk : k + n = N) {ζ : Ω → ℝ}
    (hζ : Measurable[W.G k] ζ) (h0 : ∀ ω, 0 ≤ ζ ω) (h1 : ∀ ω, ζ ω ≤ 1) (x : ℝ) :
    x * ∫ ω, ζ ω * W.pred S k ω ∂μ ≤
      ∫ ω, ζ ω * (left l d k n (W.path l 0 (W.pred S) k ω + x) -
        left l d k n (W.path l 0 (W.pred S) k ω)) ∂μ +
        (run l d (fun x => |x|) 0 N 0 - W.worth l S) := by
  have hw := pred_control (W := W) S
  have hz := hζ.mono (W.le k) le_rfl
  have hb : ∀ ω, |ζ ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (h0 ω)]; exact h1 ω
  have hb' : ∀ ω, |1 - ζ ω| ≤ 1 := fun ω => by
    rw [abs_of_nonneg (sub_nonneg.2 (h1 ω))]; linarith [h0 ω]
  have hF : Short (left l d k n) := run_short hl d lip_abs.short n k
  have sh : ∀ j ω, W.path l x (W.pred S) j ω = W.path l 0 (W.pred S) j ω + x := fun j ω => by
    rw [path_eq, path_eq]; ring
  have a := verify (l := l) (y := x) hw hl lip_abs.short n k hk.le hζ h0 h1
  have b := verify (l := l) (y := 0) hw hl lip_abs.short n k hk.le (ζ := fun ω => 1 - ζ ω)
    (measurable_const.sub hζ) (fun ω => sub_nonneg.2 (h1 ω)) (fun ω => by linarith [h0 ω])
  have c := verify (l := l) (y := 0) hw hl hF k 0 (by omega) (ζ := fun _ => 1)
    measurable_const (by simp) (by simp)
  have q : run l d (left l d k n) 0 k = run l d (fun x => |x|) 0 N := by
    rw [← hk, run_add, zero_add]
  have q0 : ∫ ω, run l d (left l d k n) 0 k (W.path l 0 (W.pred S) 0 ω) ∂μ =
      run l d (fun x => |x|) 0 N 0 := by rw [q]; simp [path]
  simp only [one_mul, zero_add] at c
  rw [q0, ← Finset.range_eq_Ico] at c
  simp only [hk, sh] at a b
  set Z := W.path l 0 (W.pred S)
  have iN : Integrable (Z N) μ := path_int hw le_rfl
  have ik := path_memLp (l := l) (y := 0) hw (by omega : k ≤ N)
  have ik' : MemLp (fun ω => Z k ω + x) 2 μ := ik.add (memLp_const x)
  have j1 : Integrable (fun ω => S ω * Z N ω) μ := sign_int h iN
  have j2 := mul_int hz hb j1
  have j3 := (mul_int hz hb h.int).const_mul x
  have a1 : ∫ ω, ζ ω * (S ω * Z N ω) ∂μ + x * ∫ ω, ζ ω * W.pred S k ω ∂μ ≤
      ∫ ω, ζ ω * |Z N ω + x| ∂μ := by
    rw [← pred_test h hζ hb, ← integral_const_mul, ← integral_add j2 j3]
    refine integral_mono (j2.add j3) (mul_int hz hb (iN.add (integrable_const x)).abs) fun ω => ?_
    have := mul_le_mul_of_nonneg_left (sub_nonneg.1 (sign_loss h (Z N ω + x) ω)) (h0 ω)
    beta_reduce
    linarith
  have mz : Measurable fun ω => 1 - ζ ω := measurable_const.sub hz
  have b1 : ∫ ω, (1 - ζ ω) * (S ω * Z N ω) ∂μ ≤ ∫ ω, (1 - ζ ω) * |Z N ω| ∂μ :=
    integral_mono (mul_int mz hb' j1) (mul_int mz hb' iN.abs) fun ω =>
      mul_le_mul_of_nonneg_left (sub_nonneg.1 (sign_loss h (Z N ω) ω)) (sub_nonneg.2 (h1 ω))
  have e0 : ∀ F : Ω → ℝ, Integrable F μ →
      ∫ ω, ζ ω * F ω ∂μ + ∫ ω, (1 - ζ ω) * F ω ∂μ = ∫ ω, F ω ∂μ := fun F hF => by
    rw [← integral_add (mul_int hz hb hF) (mul_int mz hb' hF)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have e1 := e0 _ j1
  have e2 : ∑ i ∈ Finset.Ico k N, l i * d i / 2 * ∫ ω, ζ ω * W.pred S i ω ^ 2 ∂μ +
      ∑ i ∈ Finset.Ico k N, l i * d i / 2 * ∫ ω, (1 - ζ ω) * W.pred S i ω ^ 2 ∂μ =
      ∑ i ∈ Finset.Ico k N, l i * d i / 2 * ∫ ω, W.pred S i ω ^ 2 ∂μ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_add, e0 _ (pred_sq_i S i)]
  have i5 := short_int hF ik
  have i6 := short_int hF ik'
  have e3 : ∫ ω, ζ ω * (left l d k n (Z k ω + x) - left l d k n (Z k ω)) ∂μ =
      ∫ ω, ζ ω * left l d k n (Z k ω + x) ∂μ - ∫ ω, ζ ω * left l d k n (Z k ω) ∂μ := by
    rw [← integral_sub (mul_int hz hb i6) (mul_int hz hb i5)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have e4 := e0 _ i5
  have e5 := Finset.sum_range_add_sum_Ico
    (fun i => l i * d i / 2 * ∫ ω, W.pred S i ω ^ 2 ∂μ) (by omega : k ≤ N)
  have e6 := worth_eq (l := l) h
  rw [integral_sub iN.abs j1, reward, ← e5] at e6
  rw [e3]
  linarith

/-- **The prediction is close to the slope along the path.** -/
theorem slope_close (h : W.Sign S) (hl : ∀ k, 0 ≤ l k) (hk : k + n = N) {s c : ℝ → ℝ}
    (hF : Fine (left l d k n) s c) {C : ℝ} (hC : ∀ x, c x ≤ C) {x : ℝ} (hx : 0 < x) :
    x * ∫ ω, |W.pred S k ω - s (W.path l 0 (W.pred S) k ω)| ∂μ ≤
      2 * C * x ^ 2 + 2 * (run l d (fun x => |x|) 0 N 0 - W.worth l S) := by
  have hw := pred_control (W := W) S
  set Z := W.path l 0 (W.pred S) k
  have hZ : Measurable[W.G k] Z := path_meas hw (by omega)
  have hs : Measurable[W.G k] fun ω => s (Z ω) := hF.mono.measurable.comp hZ
  have hp := pred_meas (W := W) S k
  have is : Integrable (fun ω => s (Z ω)) μ :=
    Integrable.of_bound (hs.mono (W.le k) le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => hF.bdd _)
  have ip := pred_i (W := W) S k
  have ik := path_memLp (l := l) (y := 0) hw (by omega : k ≤ N)
  have key : ∀ (σ : ℝ), |σ| = 1 → ∀ ζ : Ω → ℝ, Measurable[W.G k] ζ → (∀ ω, 0 ≤ ζ ω) →
      (∀ ω, ζ ω ≤ 1) → σ * x * ∫ ω, ζ ω * (W.pred S k ω - s (Z ω)) ∂μ ≤
        C * x ^ 2 + (run l d (fun x => |x|) 0 N 0 - W.worth l S) := by
    intro σ hσ ζ hζ h0 h1
    have hz := hζ.mono (W.le k) le_rfl
    have hb : ∀ ω, |ζ ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (h0 ω)]; exact h1 ω
    have a := slope_test h hl hk hζ h0 h1 (σ * x)
    have e : ∫ ω, ζ ω * (W.pred S k ω - s (Z ω)) ∂μ =
        ∫ ω, ζ ω * W.pred S k ω ∂μ - ∫ ω, ζ ω * s (Z ω) ∂μ := by
      rw [← integral_sub (mul_int hz hb ip) (mul_int hz hb is)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    have hsq : (σ * x) ^ 2 = x ^ 2 := by rw [mul_pow, ← sq_abs σ, hσ]; ring
    have hC0 : 0 ≤ C := (hF.c0 0).trans (hC 0)
    have ik' : MemLp (fun ω => Z ω + σ * x) 2 μ := ik.add (memLp_const _)
    have b : ∫ ω, ζ ω * (left l d k n (Z ω + σ * x) - left l d k n (Z ω)) ∂μ ≤
        ∫ ω, (σ * x * (ζ ω * s (Z ω)) + C * x ^ 2) ∂μ := by
      refine integral_mono (mul_int hz hb ((short_int hF.short ik').sub (short_int hF.short ik)))
        (((mul_int hz hb is).const_mul _).add (integrable_const _)) fun ω => ?_
      have t := (abs_le.1 (hF.taylor hC (Z ω) (σ * x))).2
      rw [hsq] at t
      have t1 := mul_le_mul_of_nonneg_left t (h0 ω)
      have t2 : ζ ω * (C * x ^ 2) ≤ C * x ^ 2 := mul_le_of_le_one_left (by positivity) (h1 ω)
      beta_reduce
      linarith
    rw [integral_add ((mul_int hz hb is).const_mul _) (integrable_const _),
      integral_const_mul] at b
    simp only [integral_const, probReal_univ, one_smul] at b
    rw [e, mul_sub]
    linarith
  have hd := hp.sub hs
  have q1 : Measurable ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Ici
  have q2 : Measurable ((Iio (0 : ℝ)).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iio
  have hi0 : ∀ (A : Set ℝ) (x : ℝ), 0 ≤ A.indicator (1 : ℝ → ℝ) x := fun A x =>
    indicator_nonneg (by simp) x
  have hi1 : ∀ (A : Set ℝ) (x : ℝ), A.indicator (1 : ℝ → ℝ) x ≤ 1 := fun A x =>
    indicator_le_self' (by simp) x
  have hi : ∀ (A : Set ℝ) (x : ℝ), |A.indicator (1 : ℝ → ℝ) x| ≤ 1 := fun A x => by
    rw [abs_of_nonneg (hi0 A x)]; exact hi1 A x
  have m1 := q1.comp hd
  have m2 := q2.comp hd
  have k1 := key 1 (by simp) _ m1 (fun ω => hi0 _ _) (fun ω => hi1 _ _)
  have k2 := key (-1) (by simp) _ m2 (fun ω => hi0 _ _) (fun ω => hi1 _ _)
  have i1 : Integrable (fun ω => W.pred S k ω - s (Z ω)) μ := ip.sub is
  have e : ∫ ω, |W.pred S k ω - s (Z ω)| ∂μ =
      ∫ ω, ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) ∘ (W.pred S k - fun ω => s (Z ω))) ω *
        (W.pred S k ω - s (Z ω)) ∂μ -
      ∫ ω, ((Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) ∘ (W.pred S k - fun ω => s (Z ω))) ω *
        (W.pred S k ω - s (Z ω)) ∂μ := by
    rw [← integral_sub (mul_int (m1.mono (W.le k) le_rfl) (fun ω => hi _ _) i1)
      (mul_int (m2.mono (W.le k) le_rfl) (fun ω => hi _ _) i1)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, Pi.sub_apply]
    rcases le_or_gt 0 (W.pred S k ω - s (Z ω)) with h | h
    · rw [indicator_of_mem (mem_Ici.2 h), indicator_of_notMem (by simpa using h), abs_of_nonneg h]
      simp
    · rw [indicator_of_notMem (by simpa using h), indicator_of_mem (mem_Iio.2 h), abs_of_neg h]
      simp
  rw [e]
  linarith

end local_bounds

end Walk

end GaussianRounds

#print axioms GaussianRounds.Walk.worth_twin
#print axioms GaussianRounds.Walk.law_le
#print axioms GaussianRounds.Walk.slope_close
