module

public import CommutingLifts.LieVerticesHigherModel

/-!
# Explicit normalized coinduction and the first cosyzygy
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

abbrev Off (G : Type) [Group G] := {g : G // g ≠ 1}

def insert (ρ : Rep R G A) : A →ₗ[R] (G → A) :=
  LinearMap.pi ρ

def erase (ρ : Rep R G A) : (G → A) →ₗ[R] (Off G → A) where
  toFun f g := f g.val - ρ g.val (f 1)
  map_add' x y := by funext g; simp only [Pi.add_apply,map_add]; abel
  map_smul' r x := by funext g; simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sub]

def extend (R : Type) [CommRing R] [Module R A] : (Off G → A) →ₗ[R] (G → A) where
  toFun x g := if h : g = 1 then 0 else x ⟨g,h⟩
  map_add' x y := by funext g; by_cases h : g = 1 <;> simp [h]
  map_smul' r x := by funext g; by_cases h : g = 1 <;> simp [h]

variable (ρ : Rep R G A)

@[simp] theorem insert_one (x : A) : insert ρ x 1 = x := by
  change ρ 1 x = x
  rw [map_one,one_apply_eq_self]

theorem insert_injective : Function.Injective (insert ρ) :=
  fun x y h => (insert_one ρ x).symm.trans ((congrFun h 1).trans (insert_one ρ y))

theorem insert_move : Equivariant ρ (coind R G A) (insert ρ) := by
  intro g x
  funext t
  change ρ t (ρ g x) = ρ (t*g) x
  rw [map_mul,mul_apply_eq_comp]

@[simp] theorem erase_insert (x : A) : erase ρ (insert ρ x) = 0 := by
  funext t
  change insert ρ x t.val - ρ t.val (insert ρ x 1) = 0
  rw [insert_one]
  exact sub_self _

@[simp] theorem erase_extend (x : Off G → A) : erase ρ (extend R x) = x := by
  funext t
  change (if h : t.val = 1 then 0 else x ⟨t.val,h⟩) - ρ t.val (extend R x 1) = _
  rw [dite_eq_right t.property,show extend R x 1 = 0 by simp [extend],map_zero,sub_zero]

theorem reconstruct (x : G → A) :
    extend R (erase ρ x) + insert ρ (x 1) = x := by
  funext t
  rw [Pi.add_apply]
  by_cases h : t = 1
  · subst t
    rw [insert_one,show extend R (erase ρ x) 1 = 0 by simp [extend],zero_add]
  change (if h : t = 1 then 0 else erase ρ x ⟨t,h⟩) + ρ t (x 1) = x t
  rw [dite_eq_right h]
  exact sub_add_cancel _ _

theorem erase_kernel {x : G → A} (h : erase ρ x = 0) : insert ρ (x 1) = x := by
  simpa only [h,map_zero,zero_add] using reconstruct ρ x

def shiftStep (g : G) : End R (Off G → A) :=
  (erase ρ).comp ((coind R G A g).comp (extend R))

theorem erase_move (g : G) (x : G → A) :
    shiftStep ρ g (erase ρ x) = erase ρ (coind R G A g x) := by
  change erase ρ (coind R G A g (extend R (erase ρ x))) = _
  rw [eq_sub_iff_add_eq.mpr (reconstruct ρ x),map_sub,
    ← insert_move ρ,map_sub,erase_insert,sub_zero]

def shift : Rep R G (Off G → A) where
  toFun := shiftStep ρ
  map_one' := by
    apply LinearMap.ext
    intro x
    change erase ρ (coind R G A 1 (extend R x)) = x
    rw [map_one,one_apply_eq_self,erase_extend]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change erase ρ (coind R G A (g*h) (extend R x)) =
      shiftStep ρ g (erase ρ (coind R G A h (extend R x)))
    rw [erase_move,map_mul,mul_apply_eq_comp]

theorem erase_equivariant : Equivariant (coind R G A) (shift ρ) (erase ρ) :=
  fun g x => (erase_move ρ g x).symm

end
end CommutingLifts.LieVertices.Higher
