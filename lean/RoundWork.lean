import RoundNudge

/-! A model of computation with real numbers. A program is a sequence of operations. Each operation
applies one function of a fixed finite list to numbers found before, for all inputs at once. -/

open Matrix Set

noncomputable section

namespace Access

open Exposure

/-- A real function of finitely many real numbers. -/
abbrev Op := Σ r : ℕ, (Fin r → ℝ) → ℝ

/-- Arithmetic operations, the square root, and the choice between two numbers by a comparison. -/
inductive Basic : Op → Prop
  | add : Basic ⟨2, fun x => x 0 + x 1⟩
  | sub : Basic ⟨2, fun x => x 0 - x 1⟩
  | mul : Basic ⟨2, fun x => x 0 * x 1⟩
  | div : Basic ⟨2, fun x => x 0 / x 1⟩
  | sqrt : Basic ⟨1, fun x => √(x 0)⟩
  | pick : Basic ⟨4, fun x => if x 0 ≤ x 1 then x 2 else x 3⟩

/-- `Runs O S N T` says that a program with `N` operations finds the numbers in `T` from those in `S`.
All numbers are functions of the input in `A`. Each operation is basic or belongs to `O`, and it is
applied to numbers found before. -/
inductive Runs {A : Type*} (O : Set Op) (S : Set (A → ℝ)) : ℕ → Set (A → ℝ) → Prop
  | start : Runs O S 0 S
  | step {N : ℕ} {T : Set (A → ℝ)} (o : Op) (x : Fin o.1 → A → ℝ) (h : Runs O S N T)
      (ho : Basic o ∨ o ∈ O) (hx : ∀ i, x i ∈ T) :
      Runs O S (N + 1) (insert (fun a => o.2 fun i => x i a) T)

/-- The entries of the input matrix and all constants. -/
def given (n d : ℕ) : Set (Matrix (Fin n) (Fin d) ℝ → ℝ) :=
  {f | (∃ i j, f = fun X => X i j) ∨ ∃ c, f = fun _ => c}

/-- The numbers in `G k` are found from the entries of an `n k × d k` matrix with at most `C (n k) (d k)`
operations, where `C` and the finite list `f` of additional continuous operations do not depend
on `k`. -/
def Cheap {n d : ℕ → ℕ} (G : ∀ k, Set (Matrix (Fin (n k)) (Fin (d k)) ℝ → ℝ)) : Prop :=
  ∃ (J : ℕ) (f : Fin J → Op) (C : ℕ), (∀ j, UniformContinuous (f j).2) ∧
    ∀ k, ∃ N T, N ≤ C * (n k * d k) ∧ Runs (range f) (given (n k) (d k)) N T ∧ G k ⊆ T

/-- The entries of the matrix returned after `m` rounds are found with a number of operations of the
order of the number of entries of the input matrix. -/
def Quick {n d : ℕ → ℕ} {w r : ℕ} (m : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) w r) : Prop :=
  Cheap fun k => {g | ∃ i s, g = fun X => (P k).output m () X i s}

section gets
variable {A : Type*} {O : Set Op} {S S' T U G H : Set (A → ℝ)} {N M : ℕ}

lemma Runs.sub (h : Runs O S N T) : S ⊆ T := by
  induction h with
  | start => exact subset_rfl
  | step o x _ _ _ ih => exact ih.trans (subset_insert _ _)

lemma Runs.widen (h : Runs O S N T) (hU : S ⊆ U) : Runs O U N (T ∪ U) := by
  induction h with
  | start => rw [union_eq_right.2 hU]; exact .start
  | step o x _ ho hx ih =>
    rw [insert_union]
    exact .step o x ih ho fun i => Or.inl (hx i)

lemma Runs.trans (h : Runs O S N T) (h' : Runs O T M U) : Runs O S (N + M) U := by
  induction h' with
  | start => exact h
  | step o x _ ho hx ih => exact .step o x ih ho hx

/-- At most `N` operations find the numbers in `G`. -/
def Gets (O : Set Op) (S : Set (A → ℝ)) (N : ℕ) (G : Set (A → ℝ)) : Prop :=
  ∃ N' ≤ N, ∃ T, Runs O S N' T ∧ G ⊆ T

lemma Gets.of_sub (h : G ⊆ S) : Gets O S N G := ⟨0, Nat.zero_le _, S, .start, h⟩

lemma Gets.mono (h : Gets O S N G) (hS : S ⊆ S') (hN : N ≤ M) (hG : H ⊆ G) : Gets O S' M H := by
  obtain ⟨N', hN', T, r, g⟩ := h
  exact ⟨N', hN'.trans hN, _, r.widen hS, (hG.trans g).trans subset_union_left⟩

lemma Gets.le (h : Gets O S N G) (hN : N ≤ M) : Gets O S M G := h.mono subset_rfl hN subset_rfl

/-- Two programs in a row. -/
lemma Gets.trans (h : Gets O S N G) (h' : Gets O (S ∪ G) M H) : Gets O S (N + M) (G ∪ H) := by
  obtain ⟨N', hN, T, r, g⟩ := h
  obtain ⟨M', hM, U, r', g'⟩ := h'
  refine ⟨N' + M', add_le_add hN hM, _, r.trans (r'.widen (union_subset r.sub g)), ?_⟩
  exact union_subset (g.trans subset_union_right) (g'.trans subset_union_left)

lemma Gets.then (h : Gets O S N G) (h' : Gets O (S ∪ G) M H) : Gets O S (N + M) H :=
  (h.trans h').mono subset_rfl le_rfl subset_union_right

lemma Gets.union (h : Gets O S N G) (h' : Gets O S M H) : Gets O S (N + M) (G ∪ H) :=
  h.trans (h'.mono subset_union_left le_rfl subset_rfl)

lemma Gets.family {ι : Type*} (s : Finset ι) {F : ι → Set (A → ℝ)} (h : ∀ i ∈ s, Gets O S N (F i)) :
    Gets O S (s.card * N) (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_sub (by simp)
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.set_biUnion_insert, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).union (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Gets.op {o : Op} (ho : Basic o ∨ o ∈ O) (x : Fin o.1 → A → ℝ) (hx : ∀ i, x i ∈ S) :
    Gets O S 1 {fun a => o.2 fun i => x i a} :=
  ⟨1, le_rfl, _, .step o x .start ho hx, singleton_subset_iff.2 (mem_insert _ _)⟩

section basic
variable {f g p q : A → ℝ} (hf : f ∈ S) (hg : g ∈ S)
include hf

lemma gets_sqrt : Gets O S 1 {fun a => √(f a)} :=
  Gets.op (.inl .sqrt) ![f] (by simpa using hf)

include hg

lemma gets_add : Gets O S 1 {fun a => f a + g a} :=
  Gets.op (.inl .add) ![f, g] (by simpa [Fin.forall_fin_two] using ⟨hf, hg⟩)

lemma gets_sub : Gets O S 1 {fun a => f a - g a} :=
  Gets.op (.inl .sub) ![f, g] (by simpa [Fin.forall_fin_two] using ⟨hf, hg⟩)

lemma gets_mul : Gets O S 1 {fun a => f a * g a} :=
  Gets.op (.inl .mul) ![f, g] (by simpa [Fin.forall_fin_two] using ⟨hf, hg⟩)

lemma gets_div : Gets O S 1 {fun a => f a / g a} :=
  Gets.op (.inl .div) ![f, g] (by simpa [Fin.forall_fin_two] using ⟨hf, hg⟩)

lemma gets_pick (hp : p ∈ S) (hq : q ∈ S) : Gets O S 1 {fun a => if f a ≤ g a then p a else q a} :=
  Gets.op (.inl .pick) ![f, g, p, q] (by simpa [Fin.forall_fin_succ] using ⟨hf, hg, hp, hq⟩)

end basic

/-- The coordinates of a vector that depends on the input. -/
def coords {ι : Type*} (v : A → ι → ℝ) : Set (A → ℝ) := range fun i a => v a i

lemma coords_sub {ι : Type*} {v : A → ι → ℝ} : coords v ⊆ S ↔ ∀ i, (fun a => v a i) ∈ S :=
  range_subset_iff

/-- One short program for each coordinate. -/
lemma gets_coords {ι : Type*} [Fintype ι] {v : A → ι → ℝ}
    (h : ∀ i, Gets O S N {fun a => v a i}) : Gets O S (Fintype.card ι * N) (coords v) := by
  refine (Gets.family Finset.univ fun i _ => h i).mono subset_rfl le_rfl ?_
  rw [coords_sub]
  intro i
  simp only [mem_iUnion]
  exact ⟨i, Finset.mem_univ i, rfl⟩

variable (h0 : ∀ c : ℝ, (fun _ => c) ∈ S)
include h0

lemma gets_sum {ι : Type*} (s : Finset ι) {f : ι → A → ℝ} (hf : ∀ i ∈ s, f i ∈ S) :
    Gets O S s.card {fun a => ∑ i ∈ s, f i a} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_sub (by simpa using h0 0)
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    simp only [Finset.sum_insert hi]
    exact (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)).then
      (gets_add (Or.inl (hf i (Finset.mem_insert_self _ _))) (Or.inr rfl))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma gets_dot {x y : A → ι → ℝ} (hx : coords x ⊆ S) (hy : coords y ⊆ S) :
    Gets O S (2 * Fintype.card ι) {fun a => x a ⬝ᵥ y a} := by
  rw [coords_sub] at hx hy
  have a := gets_coords (O := O) (v := fun a i => x a i * y a i) fun i => gets_mul (hx i) (hy i)
  have b := gets_sum (O := O) (S := S ∪ coords fun a i => x a i * y a i) (fun c => Or.inl (h0 c))
    Finset.univ (f := fun i a => x a i * y a i) fun i _ => Or.inr ⟨i, rfl⟩
  exact (a.then b).le (by rw [Finset.card_univ]; omega)

lemma gets_mulVec {M : A → Matrix κ ι ℝ} {x : A → ι → ℝ} (hM : ∀ i, coords (fun a => M a i) ⊆ S)
    (hx : coords x ⊆ S) :
    Gets O S (2 * (Fintype.card κ * Fintype.card ι)) (coords fun a => M a *ᵥ x a) :=
  (gets_coords fun i => gets_dot h0 (hM i) hx).le (le_of_eq (by ring))

omit h0 in
lemma gets_axpy {x y : A → ι → ℝ} {c : A → ℝ} (hx : coords x ⊆ S) (hc : c ∈ S) (hy : coords y ⊆ S) :
    Gets O S (2 * Fintype.card ι) (coords fun a => x a - c a • y a) := by
  rw [coords_sub] at hx hy
  refine (gets_coords (N := 2) fun i => ?_).le (le_of_eq (mul_comm _ _))
  exact (gets_mul hc (hy i)).then (gets_sub (Or.inl (hx i)) (Or.inr rfl))

/-- Normalization of a vector. -/
lemma gets_nrm {x : A → ι → ℝ} (hx : coords x ⊆ S) :
    Gets O S (3 * Fintype.card ι + 2) (coords fun a => nrm (x a)) := by
  have a := gets_dot (O := O) h0 hx hx
  have b := gets_sqrt (O := O) (S := S ∪ {fun a => x a ⬝ᵥ x a}) (Or.inr rfl)
  have ab := a.then b
  have c := gets_div (O := O) (S := S ∪ {fun a => √(x a ⬝ᵥ x a)}) (Or.inl (h0 1)) (Or.inr rfl)
  have d := gets_coords (O := O) (S := S ∪ {fun a => 1 / √(x a ⬝ᵥ x a)}) (v := fun a => nrm (x a))
    (N := 1) fun i => by
      have := gets_mul (O := O) (S := S ∪ {fun a => 1 / √(x a ⬝ᵥ x a)})
        (g := fun a => x a i) (Or.inr rfl) (Or.inl (coords_sub.1 hx i))
      simpa only [nrm, Pi.smul_apply, smul_eq_mul, one_div] using this
  exact ((ab.then c).then d).le (by omega)

variable [DecidableEq ι]

/-- One step of orthogonalization. -/
lemma gets_gs (k : ℕ) {v : ℕ → A → ι → ℝ} {x : A → ι → ℝ} (hv : ∀ l < k, coords (v l) ⊆ S)
    (hx : coords x ⊆ S) : Gets O S (4 * k * Fintype.card ι + 3 * Fintype.card ι + 2)
      (coords fun a => gs k (fun l => v l a) (x a)) := by
  have rest : ∀ j ≤ k, Gets O S (4 * j * Fintype.card ι)
      (coords fun a => x a - ∑ l ∈ Finset.range j, (v l a ⬝ᵥ x a) • v l a) := by
    intro j
    induction j with
    | zero => intro _; exact .of_sub (by simpa using hx)
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      set y : A → ι → ℝ := fun a => x a - ∑ l ∈ Finset.range j, (v l a ⬝ᵥ x a) • v l a with hy
      have b := (gets_dot (O := O) h0 (hv j (by omega)) hx).mono
        (subset_union_left (t := coords y)) le_rfl subset_rfl
      have c := gets_axpy (O := O) (S := S ∪ coords y ∪ {fun a => v j a ⬝ᵥ x a}) (x := y) (y := v j)
        (c := fun a => v j a ⬝ᵥ x a) (subset_union_right.trans subset_union_left) (Or.inr rfl)
        ((hv j (by omega)).trans (subset_union_left.trans subset_union_left))
      have e : (fun a => x a - ∑ l ∈ Finset.range (j + 1), (v l a ⬝ᵥ x a) • v l a) =
          fun a => y a - (v j a ⬝ᵥ x a) • v j a := by
        funext a; rw [Finset.sum_range_succ, hy, sub_sub]
      rw [e]
      exact (a.then (b.then c)).le (le_of_eq (by ring))
  have fin := gets_nrm (O := O) (S := S ∪ coords fun a => x a - ∑ l ∈ Finset.range k,
    (v l a ⬝ᵥ x a) • v l a) (fun c => Or.inl (h0 c)) subset_union_right
  have e : (fun a => gs k (fun l => v l a) (x a)) =
      fun a => nrm (x a - ∑ l ∈ Finset.range k, (v l a ⬝ᵥ x a) • v l a) := by
    funext a; rw [gs, rest_eq]
  rw [e]
  exact ((rest k le_rfl).then fin).le (le_of_eq (by ring))

end gets

end Access
