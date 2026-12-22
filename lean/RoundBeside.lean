import RoundNudge

/-! Along any sequence of good transcripts, the algorithm of a plan finds nearly the same
directions on two matrices whose difference is negligible in operator norm. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

/-- A track, matrices `X` that agree with its transcripts, and nearby matrices `Y`. -/
structure Beside {n d : ℕ → ℕ} (u C : ℝ) (τ : ℕ → ℝ) (ω : ∀ t, Fin (n t) → unitInterval)
    (ξ : ∀ t, ℕ → (Fin (d t) → ℝ) × (Fin (n t) → ℝ))
    (X Y : ∀ t, Matrix (Fin (n t)) (Fin (d t)) ℝ) : Prop where
  track : p.Track u τ ω ξ
  pos : 0 < u
  dirs : ∀ t, ∀ k < (m + 1) * w,
    p.dirs (ω t) (X t) k = (lft (p.machine (ω t)) (ξ t) k, rgt (p.machine (ω t)) (ξ t) k)
  image : ∀ t, ∀ k < (m + 1) * w,
    X t *ᵥ rgt (p.machine (ω t)) (ξ t) k = img (p.machine (ω t)) (ξ t) k
  size : ∀ t, Bound (X t) (C * √(n t))
  close : ∀ t, Bound (Y t - X t) (τ t * √(n t))

namespace Beside
variable {p} {n d : ℕ → ℕ} {u C : ℝ} {τ : ℕ → ℝ} {ω : ∀ t, Fin (n t) → unitInterval}
  {ξ : ∀ t, ℕ → (Fin (d t) → ℝ) × (Fin (n t) → ℝ)}
  {X Y : ∀ t, Matrix (Fin (n t)) (Fin (d t)) ℝ} (h : p.Beside u C τ ω ξ X Y)
include h

lemma ratio : ∀ᶠ t in atTop, 0 < d t ∧ (n t : ℝ) / d t ≤ (u ^ 2)⁻¹ + 1 := by
  have h1 : Tendsto (fun t => (n t : ℝ) / d t) atTop (𝓝 (u ^ 2)⁻¹) := by
    have h2 := (h.track.ratio.pow 2).inv₀ (by have := h.pos; positivity)
    refine h2.congr fun t => ?_
    rw [Real.sq_sqrt (by positivity), inv_div]
  filter_upwards [h1.eventually_le_const (lt_add_one _), h.track.cols.eventually_gt_atTop 0]
    with t h3 h4
  exact ⟨h4, h3⟩

/-- Images of nearby vectors under the two matrices are near each other. -/
lemma image_near {v v' : ∀ t, Fin (d t) → ℝ} (h1 : ∀ t, Unit0 (v' t))
    (h2 : Small atTop fun t => √(d t) • v' t - √(d t) • v t) :
    Small atTop fun t => Y t *ᵥ v' t - X t *ᵥ v t := by
  have e1 : Small atTop fun t => (Y t - X t) *ᵥ v' t := by
    refine small_of_le (f := fun t => τ t ^ 2) ?_ (by simpa using h.track.small.pow 2)
    filter_upwards [h.track.rows] with t hn
    have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
    have a := (h.close t).1 (v' t)
    rw [mul_pow, Real.sq_sqrt hn'.le] at a
    rw [ip, inv_mul_le_iff₀ hn']
    refine a.trans ?_
    have b := (h1 t).le_one
    have c : 0 ≤ τ t ^ 2 * n t := by positivity
    nlinarith
  have e2 : Small atTop fun t => X t *ᵥ (v' t - v t) := by
    refine small_of_le (f := fun t => C ^ 2 * ip (√(d t) • v' t - √(d t) • v t)
      (√(d t) • v' t - √(d t) • v t)) ?_ (by simpa using h2.const_mul (C ^ 2))
    filter_upwards [h.track.rows, h.ratio] with t hn hd
    have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
    have a := (h.size t).1 (v' t - v t)
    rw [mul_pow, Real.sq_sqrt hn'.le] at a
    rw [← smul_sub, ip_scale hd.1, ip, inv_mul_le_iff₀ hn']
    refine a.trans (le_of_eq ?_)
    ring
  refine (e1.add e2).congr (Eventually.of_forall fun t => ?_)
  rw [sub_mulVec, mulVec_sub]; abel

/-- The same for the transposed matrices. -/
lemma back_near {b b' : ∀ t, Fin (n t) → ℝ} (h1 : ∀ t, Unit0 (b' t))
    (h2 : Small atTop fun t => √(n t) • b' t - √(n t) • b t) :
    Small atTop fun t => (Y t)ᵀ *ᵥ b' t - (X t)ᵀ *ᵥ b t := by
  set K := (u ^ 2)⁻¹ + 1 with hK
  have e1 : Small atTop fun t => (Y t - X t)ᵀ *ᵥ b' t := by
    refine small_of_le (f := fun t => K * τ t ^ 2) ?_
      (by simpa using (h.track.small.pow 2).const_mul K)
    filter_upwards [h.track.rows, h.ratio] with t hn hd
    have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
    have hd' : (0 : ℝ) < d t := by exact_mod_cast hd.1
    have a := (h.close t).2 (b' t)
    rw [mul_pow, Real.sq_sqrt hn'.le] at a
    have a2 : τ t ^ 2 * n t * (b' t ⬝ᵥ b' t) ≤ τ t ^ 2 * n t := by
      have b := (h1 t).le_one
      have c : 0 ≤ τ t ^ 2 * n t := by positivity
      nlinarith
    calc ip _ _ ≤ (d t : ℝ)⁻¹ * (τ t ^ 2 * n t) := by
          rw [ip]; gcongr; exact a.trans a2
      _ = (n t : ℝ) / d t * τ t ^ 2 := by ring
      _ ≤ K * τ t ^ 2 := by gcongr; exact hd.2
  have e2 : Small atTop fun t => (X t)ᵀ *ᵥ (b' t - b t) := by
    refine small_of_le (f := fun t => K * C ^ 2 * ip (√(n t) • b' t - √(n t) • b t)
      (√(n t) • b' t - √(n t) • b t)) ?_ (by simpa using h2.const_mul (K * C ^ 2))
    filter_upwards [h.track.rows, h.ratio] with t hn hd
    have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
    have hd' : (0 : ℝ) < d t := by exact_mod_cast hd.1
    have a := (h.size t).2 (b' t - b t)
    rw [mul_pow, Real.sq_sqrt hn'.le] at a
    rw [← smul_sub, ip_scale hn]
    have c := dot_self_nonneg (b' t - b t)
    calc ip _ _ ≤ (d t : ℝ)⁻¹ * (C ^ 2 * n t * ((b' t - b t) ⬝ᵥ (b' t - b t))) := by
          rw [ip]; gcongr
      _ = (n t : ℝ) / d t * (C ^ 2 * ((b' t - b t) ⬝ᵥ (b' t - b t))) := by ring
      _ ≤ K * (C ^ 2 * ((b' t - b t) ⬝ᵥ (b' t - b t))) := by gcongr; exact hd.2
      _ = _ := by ring
  refine (e1.add e2).congr (Eventually.of_forall fun t => ?_)
  rw [transpose_sub, sub_mulVec, mulVec_sub]; abel

/-- Left directions on the second matrix follow the same row functions. -/
lemma left_near {k : ℕ} (hk : k < (m + 1) * w)
    (ih : ∀ l < k, Small atTop (fun t => √(n t) • (p.dirs (ω t) (Y t) l).1 -
        fun a => p.φ l (data (ω t) (ξ t) a)) ∧
      Small atTop fun t => √(d t) • (p.dirs (ω t) (Y t) l).2 -
        √(d t) • rgt (p.machine (ω t)) (ξ t) l) :
    Small atTop fun t => √(n t) • (p.dirs (ω t) (Y t) k).1 -
      fun a => p.φ k (data (ω t) (ξ t) a) := by
  by_cases hA : p.φ k = 0
  · refine small_zero.congr (Eventually.of_forall fun t => ?_)
    have h1 : (p.dirs (ω t) (Y t) k).1 = 0 := by
      by_cases hw : k < w
      · rw [dirs_left, if_pos hw]
      · rw [p.dirs_idle (ω t) (Y t) (k := k) fun h => h.elim hw fun h => h hA]; rfl
    rw [h1]; funext a; simp [hA]
  have hw : ¬k < w := fun hw => hA (p.first k hw)
  have hnoise : ∀ l < k, p.Active l → Small atTop fun t =>
      (Y t *ᵥ (p.dirs (ω t) (Y t) l).2 - √(d t) • (p.dirs (ω t) (Y t) l).1) - (ξ t l).2 := by
    intro l hl hA
    have hl' := hl.trans hk
    obtain ⟨h1, h2⟩ := ih l hl
    have h3 := Track.small_scale h1 (h.track.tame hl') h.track.ratio
    have h4 := h.image_near (fun t => p.dirs_unit (ω t) (Y t) l) h2
    refine ((h4.add ((h.track.follow l hl').2 hA).2).sub h3).congr ?_
    filter_upwards [h.track.rows] with t hn
    have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
    have h5 : √(d t / n t : ℝ) * √(n t) = √(d t) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn'.ne']
    rw [smul_smul, h5, h.image t l hl']; abel
  have hy := h.track.near_rows p (G := fun l t =>
    Y t *ᵥ (p.dirs (ω t) (Y t) l).2 - √(d t) • (p.dirs (ω t) (Y t) l).1) hnoise
  have h1 := normalize (k := k) (b := fun l t => (p.dirs (ω t) (Y t) l).1)
    (Φ := fun l t a => p.φ l (data (ω t) (ξ t) a)) h.track.rows
    (fun i hi => (ih i hi).1) (fun i hi => h.track.tame (hi.trans hk))
    (fun i hi => h.track.orth i (hi.trans hk) k hk hi.ne) hy (h.track.unit k hk hA)
  refine h1.congr (Eventually.of_forall fun t => ?_)
  conv_rhs => rw [dirs_left, if_neg hw]
  rfl

/-- Right directions on the second matrix stay near those of the transcript. -/
lemma right_near {k : ℕ} (hk : k < (m + 1) * w)
    (ih : ∀ l < k, Small atTop fun t => √(d t) • (p.dirs (ω t) (Y t) l).2 -
        √(d t) • rgt (p.machine (ω t)) (ξ t) l)
    (hl : Small atTop fun t => √(n t) • (p.dirs (ω t) (Y t) k).1 -
      fun a => p.φ k (data (ω t) (ξ t) a)) :
    Small atTop fun t => √(d t) • (p.dirs (ω t) (Y t) k).2 -
      √(d t) • rgt (p.machine (ω t)) (ξ t) k := by
  by_cases hw : k < w
  · refine small_zero.congr ?_
    filter_upwards [h.track.cols.eventually_ge_atTop w] with t ht
    rw [p.dirs_axis (ω t) (Y t) ht hw, p.rgt_axis (ω t) (ξ t) ht hw, sub_self]
  by_cases hA : p.Active k
  swap
  · refine small_zero.congr (Eventually.of_forall fun t => ?_)
    rw [p.dirs_idle (ω t) (Y t) hA, p.idle_rgt (ω t) (ξ t) hA]
    simp
  set K := (u ^ 2)⁻¹ + 1 with hK
  let v : ℕ → ∀ t, Fin (d t) → ℝ := fun i t => rgt (p.machine (ω t)) (ξ t) i
  let v' : ℕ → ∀ t, Fin (d t) → ℝ := fun i t => (p.dirs (ω t) (Y t) i).2
  let z : ∀ t, Fin (d t) → ℝ := fun t => (X t)ᵀ *ᵥ lft (p.machine (ω t)) (ξ t) k
  let z' : ∀ t, Fin (d t) → ℝ := fun t => (Y t)ᵀ *ᵥ (p.dirs (ω t) (Y t) k).1
  let x : ∀ t, Fin (d t) → ℝ := fun t => z t - ∑ i ∈ Finset.range k, (v i t ⬝ᵥ z t) • v i t
  have hv : ∀ i t, Unit0 (v i t) := fun i t => rgt_unit _ _ _
  have hz : Small atTop fun t => z' t - z t := by
    refine h.back_near (fun t => p.dirs_unit_left (ω t) (Y t) k) ?_
    refine (hl.sub (h.track.follow k hk).1).congr (Eventually.of_forall fun t => ?_)
    abel
  have hx : ∀ t, v k t = nrm (x t) := by
    intro t
    have h1 := p.dirs_right (ω t) (X t) k
    rw [if_neg hw, h.dirs t k hk, gs_congr fun l hl => by rw [h.dirs t l (hl.trans hk)], gs,
      rest_eq] at h1
    exact h1
  have hlen : ∀ᶠ t in atTop, |√(x t ⬝ᵥ x t) / √(d t) - 1| ≤ τ t := by
    filter_upwards [((h.track.follow k hk).2 hA).1, h.ratio] with t ht hd
    have hd' : (0 : ℝ) < √(d t) := Real.sqrt_pos.2 (by exact_mod_cast hd.1)
    have h1 : v k t ⬝ᵥ v k t = 1 := ht
    have h2 : lft (p.machine (ω t)) (ξ t) k ≠ 0 := by
      intro h0
      have h3 : x t = 0 := by simp only [x, z, h0, mulVec_zero, dotProduct_zero, zero_smul,
        Finset.sum_const_zero, sub_zero]
      rw [hx t, h3] at h1
      simp [nrm] at h1
    have h3 := (lft_unit (p.machine (ω t)) (ξ t) k).resolve_left h2
    have h4 : √(x t ⬝ᵥ x t) = len (p.machine (ω t)) (ξ t) k := by
      calc √(x t ⬝ᵥ x t) = v k t ⬝ᵥ (√(x t ⬝ᵥ x t) • v k t) := by
            rw [dotProduct_smul, h1, smul_eq_mul, mul_one]
        _ = v k t ⬝ᵥ x t := by
            congr 1
            rw [hx t]; exact nrm_scale _
        _ = v k t ⬝ᵥ z t := by
            simp only [x]
            rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_zero, sub_zero]
            intro i hi
            rw [dotProduct_smul, rgt_orthogonal _ _ (Finset.mem_range.1 hi).ne', smul_zero]
        _ = lft (p.machine (ω t)) (ξ t) k ⬝ᵥ img (p.machine (ω t)) (ξ t) k := by
            rw [dotProduct_mulVec, vecMul_transpose, h.image t k hk, dotProduct_comm]
        _ = _ := by rw [lft_img _ _ le_rfl, ht, h3]; ring
    have h5 := (h.track.good t).len k hk h2
    rw [Fintype.card_fin] at h5
    rw [h4, div_sub_one hd'.ne', abs_div, abs_of_pos hd', div_le_iff₀ hd']
    exact h5
  have hc : Tendsto (fun t => √(x t ⬝ᵥ x t) / √(d t) - 1) atTop (𝓝 0) :=
    squeeze_zero_norm' hlen h.track.small
  have hd0 : ∀ᶠ t in atTop, 0 < d t := h.ratio.mono fun t ht => ht.1
  have hT : ∀ i, Tame atTop fun t => √(d t) • v i t := by
    intro i
    refine ⟨1, ?_⟩
    filter_upwards [hd0] with t ht
    rw [ip_scale ht]; exact (hv i t).le_one
  -- coefficients along earlier directions are bounded on the right scale
  have ha : ∀ i, ∀ᶠ t in atTop, ((v i t ⬝ᵥ z t) / √(d t)) ^ 2 ≤ C ^ 2 * K := by
    intro i
    filter_upwards [h.ratio, h.track.rows] with t hd hn
    have hd' : (0 : ℝ) < d t := by exact_mod_cast hd.1
    have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
    have h1 : (v i t ⬝ᵥ z t) ^ 2 ≤ (v i t ⬝ᵥ v i t) * (z t ⬝ᵥ z t) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v i t) (z t)
      simpa only [dotProduct, sq] using this
    have h2 := (h.size t).2 (lft (p.machine (ω t)) (ξ t) k)
    rw [mul_pow, Real.sq_sqrt hn'.le] at h2
    have h3 : z t ⬝ᵥ z t ≤ C ^ 2 * n t := by
      refine h2.trans ?_
      have a := (lft_unit (p.machine (ω t)) (ξ t) k).le_one
      have b : 0 ≤ C ^ 2 * n t := by positivity
      nlinarith
    have h4 : (v i t ⬝ᵥ z t) ^ 2 ≤ C ^ 2 * n t := by
      have a := (hv i t).le_one
      have b := dot_self_nonneg (z t)
      nlinarith
    rw [div_pow, Real.sq_sqrt hd'.le, div_le_iff₀ hd']
    refine h4.trans ?_
    have h5 := (div_le_iff₀ hd').1 hd.2
    calc C ^ 2 * n t ≤ C ^ 2 * (K * d t) := by gcongr
      _ = _ := by ring
  have hy : Small atTop fun t => (z' t - ∑ i ∈ Finset.range k, (v i t ⬝ᵥ z t) • v' i t) -
      √(d t) • v k t := by
    have h1 : Small atTop fun t => ∑ i ∈ Finset.range k, ((v i t ⬝ᵥ z t) / √(d t)) •
        (√(d t) • v' i t - √(d t) • v i t) := by
      refine Small.sum (a := fun i t => ((v i t ⬝ᵥ z t) / √(d t)) •
        (√(d t) • v' i t - √(d t) • v i t)) fun i hi => ?_
      exact (ih i (Finset.mem_range.1 hi)).scale (ha i)
    refine ((hz.add ((hT k).smul_small hc)).sub h1).congr ?_
    filter_upwards [hd0] with t ht
    have hd' : √(d t : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast ht)).ne'
    have e1 : (√(x t ⬝ᵥ x t) / √(d t) - 1) • √(d t) • v k t = x t - √(d t) • v k t := by
      rw [smul_smul, sub_mul, div_mul_cancel₀ _ hd', one_mul, sub_smul]
      congr 1
      rw [hx t]; exact nrm_scale _
    have e2 : ∑ i ∈ Finset.range k, ((v i t ⬝ᵥ z t) / √(d t)) •
        (√(d t) • v' i t - √(d t) • v i t) = ∑ i ∈ Finset.range k, (v i t ⬝ᵥ z t) • v' i t -
          ∑ i ∈ Finset.range k, (v i t ⬝ᵥ z t) • v i t := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_sub, smul_smul, div_mul_cancel₀ _ hd', smul_sub]
    rw [e1, e2]
    simp only [x]
    abel
  have h1 := normalize (n := d) (k := k) (b := v') (Φ := fun i t => √(d t) • v i t) hd0
    (fun i hi => ih i hi) (fun i _ => hT i) (fun i hi => ?_) hy ?_
  · refine h1.congr (Eventually.of_forall fun t => ?_)
    have e := gs_shift (v := fun i => v' i t) (fun i => p.dirs_unit (ω t) (Y t) i)
      (fun i j hij => p.dirs_orthogonal (ω t) (Y t) hij) k (z' t) fun i => v i t ⬝ᵥ z t
    have e' : (p.dirs (ω t) (Y t) k).2 = gs k (fun i => v' i t) (z' t) := by
      rw [dirs_right, if_neg hw]
    rw [e', ← e]; rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd0] with t ht
    rw [ip_scale ht, rgt_orthogonal _ _ hi.ne]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd0, ((h.track.follow k hk).2 hA).1] with t ht h2
    rw [ip_scale ht]; exact h2.symm

/-- All directions on the second matrix are near those of the transcript. -/
theorem all_near (k : ℕ) (hk : k < (m + 1) * w) :
    Small atTop (fun t => √(n t) • (p.dirs (ω t) (Y t) k).1 -
        fun a => p.φ k (data (ω t) (ξ t) a)) ∧
      Small atTop fun t => √(d t) • (p.dirs (ω t) (Y t) k).2 -
        √(d t) • rgt (p.machine (ω t)) (ξ t) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 := h.left_near hk fun l hl => ih l hl (hl.trans hk)
    exact ⟨h1, h.right_near hk (fun l hl => (ih l hl (hl.trans hk)).2) h1⟩

/-- The returned frames are near each other. -/
theorem frames_near : Tendsto (fun t => gap (p.finish fun k => (p.dirs (ω t) (Y t) k).2)
    (p.finish fun k => (p.dirs (ω t) (X t) k).2)) atTop (𝓝 0) := by
  have h1 : ∀ᶠ t in atTop, ∀ k ∈ Finset.range ((m + 1) * w), p.Active k →
      (p.dirs (ω t) (Y t) k).2 ⬝ᵥ (p.dirs (ω t) (Y t) k).2 = 1 := by
    rw [Finset.eventually_all]
    intro k hk
    have hk' := Finset.mem_range.1 hk
    by_cases hA : p.Active k
    · filter_upwards [((h.track.follow k hk').2 hA).1, h.ratio,
        (h.all_near k hk').2.eventually_lt_const one_pos] with t h2 h3 h4 _
      refine (p.dirs_unit (ω t) (Y t) k).resolve_left fun h0 => ?_
      rw [← smul_sub, ip_scale h3.1, h0, zero_sub, neg_dotProduct_neg, h2] at h4
      exact lt_irrefl _ h4
    · exact Eventually.of_forall fun t h => absurd h hA
  have h2 : Tendsto (fun t => (∑ k ∈ Finset.range ((m + 1) * w),
      ip (√(d t) • (p.dirs (ω t) (Y t) k).2 - √(d t) • rgt (p.machine (ω t)) (ξ t) k)
        (√(d t) • (p.dirs (ω t) (Y t) k).2 - √(d t) • rgt (p.machine (ω t)) (ξ t) k)) *
      ∑ s, ∑ k ∈ Finset.range ((m + 1) * w), p.c k s ^ 2) atTop (𝓝 0) := by
    have := (tendsto_finsetSum (Finset.range ((m + 1) * w)) fun k hk =>
      (h.all_near k (Finset.mem_range.1 hk)).2).mul_const
        (∑ s, ∑ k ∈ Finset.range ((m + 1) * w), p.c k s ^ 2)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h2
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => sq_nonneg _
  filter_upwards [h1, h.track.framed, h.ratio] with t a b hd
  have e1 : p.finish (fun k => (p.dirs (ω t) (Y t) k).2) =
      p.combine fun k => (p.dirs (ω t) (Y t) k).2 := by
    rw [finish, if_pos]
    exact p.combine_frame (fun k l hl => p.dirs_orthogonal (ω t) (Y t) hl)
      fun k hk hA => a k (Finset.mem_range.2 hk) hA
  have e2 : p.finish (fun k => (p.dirs (ω t) (X t) k).2) =
      p.combine (rgt (p.machine (ω t)) (ξ t)) := by
    rw [p.finish_congr (v' := rgt (p.machine (ω t)) (ξ t)) fun k hk => by rw [h.dirs t k hk],
      finish, if_pos b]
  rw [e1, e2]
  refine (p.gap_combine _ _).trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [← smul_sub, ip_scale hd.1]

end Beside

end Plan

end Access

#print axioms Access.Plan.Beside.left_near
#print axioms Access.Plan.Beside.frames_near
