module

public import CommutingLifts.LieVerticesRecurrence

/-!
# Coordinate complexes natural in the coefficient representation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]

abbrev Rep (R G A : Type) [CommRing R] [Group G] [AddCommGroup A] [Module R A] :=
  Representation R G A

def post {I : Type} (f : A →ₗ[R] M) : (I → A) →ₗ[R] (I → M) where
  toFun v i := f (v i)
  map_add' x y := funext fun i => map_add f (x i) (y i)
  map_smul' r x := funext fun i => map_smul f r (x i)

@[simp] theorem post_apply {I : Type} (f : A →ₗ[R] M) (x : I → A) (i : I) :
    post f x i = f (x i) := rfl

def Equivariant (ρ : Rep R G A) (σ : Rep R G M) (f : A →ₗ[R] M) : Prop :=
  ∀ g x, f (ρ g x) = σ g (f x)

def Fixed (ρ : Rep R G A) (x : A) : Prop := ∀ g, ρ g x = x

/-- This convention embeds a module by x ↦ (g ↦ g x). -/
def coind (R G A : Type) [CommRing R] [Group G] [AddCommGroup A] [Module R A] :
    Rep R G (G → A) where
  toFun g := { toFun := fun v x => v (x*g)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun v => funext fun x => congrArg v (mul_one x)
  map_mul' g h := LinearMap.ext fun v => funext fun x => congrArg v (mul_assoc x g h).symm

/-- Index n represents cochain degree n-1. Index 0 is empty. -/
structure Model (R G : Type) [CommRing R] [Group G] where
  idx : ℕ → Type
  empty : IsEmpty (idx 0)
  pt : idx 1
  unique : ∀ i : idx 1, i = pt
  d : ∀ {A : Type} [AddCommGroup A] [Module R A],
    Rep R G A → ∀ n, (idx n → A) →ₗ[R] (idx (n+1) → A)
  square : ∀ {A : Type} [AddCommGroup A] [Module R A]
    (ρ : Rep R G A) n x, d ρ (n+1) (d ρ n x) = 0
  natural : ∀ {A M : Type} [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    (ρ : Rep R G A) (σ : Rep R G M) (f : A →ₗ[R] M), Equivariant ρ σ f →
      ∀ n x, d σ n (post f x) = post f (d ρ n x)
  start : ∀ {A : Type} [AddCommGroup A] [Module R A] (ρ : Rep R G A) x,
    d ρ 1 x = 0 ↔ Fixed ρ (x pt)

namespace Model

variable (C : Model R G)

def acyclic (ρ : Rep R G A) : Prop :=
  ∀ n x, C.d ρ (n+2) x = 0 → ∃ y, C.d ρ (n+1) y = x

def Resolves : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module R A], C.acyclic (coind R G A)

def window (ρ : Rep R G A) (n : ℕ) : Window R where
  left := box R (C.idx n → A)
  mid := box R (C.idx (n+1) → A)
  right := box R (C.idx (n+2) → A)
  u := C.d ρ n
  d := C.d ρ (n+1)
  dd := C.square ρ n

abbrev H (ρ : Rep R G A) (n : ℕ) := (C.window ρ n).H

def adjacent (ρ : Rep R G A) (n : ℕ) : Adjacent R :=
  ⟨box R (C.idx n → A),box R (C.idx (n+1) → A),
    box R (C.idx (n+2) → A),box R (C.idx (n+3) → A),
    C.d ρ n,C.d ρ (n+1),C.d ρ (n+2),C.square ρ n,C.square ρ (n+1)⟩

omit [Module R A] in
theorem vacuous (x : C.idx 0 → A) : x = 0 :=
  funext fun i => (C.empty.false i).elim

omit [AddCommGroup A] [Module R A] in
theorem base_const (x : C.idx 1 → A) : (fun _ : C.idx 1 => x C.pt) = x :=
  funext fun i => congrArg x (C.unique i).symm

end Model

end
end CommutingLifts.LieVertices.Higher
