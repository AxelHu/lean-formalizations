module
public import CommutingLifts.LieVerticesRelativeFaces

/-!
# The signed augmented simplicial boundary on word coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}


theorem Walk.shape (ha : Walk E Y x a) (hb : Walk E Y y b)
    (hs : dim x = dim y) (he : a.length = b.length) : a.map dim = b.map dim := by
  induction a generalizing x y b with
  | nil =>
    cases b with
    | nil => rfl
    | cons => simp at he
  | cons z a ih =>
    cases b with
    | nil => simp at he
    | cons u b =>
      obtain ⟨hz,ha⟩ := walk_cons.mp ha
      obtain ⟨hu,hb⟩ := walk_cons.mp hb
      have hd : dim z = dim u := by rw [hz.dim_eq,hu.dim_eq,hs]
      rw [List.map_cons,List.map_cons,hd,ih ha hb hd (by simpa using he)]

theorem Walk.gap (ha : Walk E Y ⊥ (a ++ x :: b))
    (hs : Walk E Y ⊥ (s ++ y :: t)) (he : a ++ b = s ++ t) :
    a.length = s.length := by
  have hl := congrArg List.length he
  simp only [List.length_append] at hl
  have hd := ha.shape hs rfl (by simp only [List.length_append,List.length_cons]; omega)
  have h₁ := congrArg (fun l : List P => (l.map dim).sum) he
  have h₂ := congrArg List.sum hd
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at h₁ h₂
  have hx := (walk_insert.mp ha).2.1.dim_eq
  have hy := (walk_insert.mp hs).2.1.dim_eq
  rw [(walk_insert.mp ha).1.level] at hx
  rw [(walk_insert.mp hs).1.level] at hy
  omega

variable [Fintype P] {A : Type} [AddCommGroup A] {f : List P → A}

/-- For each missing position i, insert every possible vertex. This is
the coefficient at s of the alternating sum of all vertex deletions.
In particular the coefficient of the empty list is the augmentation. -/
def deletion (f : List P → A) (s : List P) : A :=
  ∑ i ∈ range (s.length+1), (-1 : ℤ)^i • ∑ x : P, f (s.take i ++ x :: s.drop i)

omit [Lattice P] [OrderBot P] [Geometry P] in
theorem deletion_nil (f : List P → A) : deletion f [] = ∑ x, f [x] := by
  simp [deletion]

theorem deletion_at (hf : ∀ ⦃a⦄, f a ≠ 0 → Walk E Y ⊥ a) (hx : f (a ++ x :: b) ≠ 0) :
    deletion f (a++b) = (-1 : ℤ)^a.length • ∑ y, f (a ++ y :: b) := by
  unfold deletion
  rw [sum_eq_single a.length]
  · rw [List.take_left,List.drop_left]
  · intro i hi hn
    have hl := Nat.le_of_lt_succ (mem_range.mp hi)
    have hz (z : P) : f ((a++b).take i ++ z :: (a++b).drop i) = 0 := by
      by_contra hh
      have := (hf hx).gap (hf hh) (List.take_append_drop i (a++b)).symm
      rw [List.length_take,min_eq_left hl] at this
      exact hn this.symm
    simp [hz]
  · simp

theorem deletion_iff (hf : ∀ ⦃a⦄, f a ≠ 0 → Walk E Y ⊥ a) :
    deletion f = 0 ↔ ∀ a b, (∑ x : P, f (a ++ x :: b)) = 0 := by
  constructor
  · intro hd a b
    by_cases hz : ∀ x, f (a ++ x :: b) = 0
    · exact sum_eq_zero fun x _ => hz _
    obtain ⟨x,hx⟩ := not_forall.mp hz
    have he := (deletion_at hf hx).symm.trans (congrFun hd (a++b))
    have ht := congrArg (fun w : A => (-1 : ℤ)^a.length • w) he
    simpa only [Pi.zero_apply,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,
      one_smul,smul_zero] using ht
  · intro h
    funext s
    simp [deletion,h]

theorem cycle_deletion : Cycle E Y f ↔ OnFlags E Y f ∧ deletion f = 0 := by
  constructor
  · intro hc
    exact ⟨hc.support,(deletion_iff (fun _ h => (hc.support h).walk)).mpr hc.panel⟩
  · rintro ⟨hs,hd⟩
    exact ⟨hs,(deletion_iff (fun _ h => (hs h).walk)).mp hd⟩

theorem short_deletion : ShortCycle E Y f ↔
    (∀ ⦃a⦄, f a ≠ 0 → Short E Y a) ∧ deletion f = 0 := by
  constructor
  · intro hc
    exact ⟨hc.support,(deletion_iff (fun _ h => (hc.support h).walk)).mpr hc.panel⟩
  · rintro ⟨hs,hd⟩
    exact ⟨hs,(deletion_iff (fun _ h => (hs h).walk)).mp hd⟩

end
end CommutingLifts.LieVertices.Relative
