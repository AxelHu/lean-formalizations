module

public import CommutingLifts.LieVerticesHigherContract

/-!
# Dimension shifting on actual cycles
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

theorem post_injective {I : Type} {f : A →ₗ[R] M} (h : Function.Injective f) :
    Function.Injective (post (I := I) f) := fun _ _ he => funext fun i => h (congrFun he i)

theorem post_insert {I : Type} (ρ : Rep R G A) (x : I → A) :
    post (erase ρ) (post (insert ρ) x) = 0 :=
  funext fun i => erase_insert ρ (x i)

theorem post_extend {I : Type} (ρ : Rep R G A) (x : I → Off G → A) :
    post (erase ρ) (post (extend R) x) = x :=
  funext fun i => erase_extend ρ (x i)

def unit (R G A : Type) [CommRing R] [Group G] [AddCommGroup A] [Module R A] :
    (G → A) →ₗ[R] A := LinearMap.proj 1

theorem post_kernel {I : Type} (ρ : Rep R G A) {y : I → G → A}
    (h : post (erase ρ) y = 0) : post (insert ρ) (post (unit R G A) y) = y :=
  funext fun i => erase_kernel ρ (congrFun h i)

namespace Model

variable (C : Model R G) (ρ : Rep R G A)

theorem lift_insert (n : ℕ) (x : C.idx n → A) :
    C.d (coind R G A) n (post (insert ρ) x) = post (insert ρ) (C.d ρ n x) :=
  C.natural _ _ _ (insert_move ρ) n x

theorem lift_erase (n : ℕ) (x : C.idx n → G → A) :
    C.d (shift ρ) n (post (erase ρ) x) = post (erase ρ) (C.d (coind R G A) n x) :=
  C.natural _ _ _ (erase_equivariant ρ) n x

def connect (n : ℕ) : (C.idx (n+1) → Off G → A) →ₗ[R] (C.idx (n+2) → A) :=
  (post (unit R G A)).comp ((C.d (coind R G A) (n+1)).comp (post (extend R)))

theorem connect_lift {n : ℕ} {x : C.idx (n+1) → Off G → A}
    (hx : C.d (shift ρ) (n+1) x = 0) :
    post (insert ρ) (C.connect n x) =
      C.d (coind R G A) (n+1) (post (extend R) x) := by
  refine post_kernel ρ (y := C.d (coind R G A) (n+1) (post (extend R) x)) ?_
  rw [← C.lift_erase,post_extend,hx]

theorem connect_closed {n : ℕ} {x : C.idx (n+1) → Off G → A}
    (hx : C.d (shift ρ) (n+1) x = 0) : C.d ρ (n+2) (C.connect n x) = 0 := by
  apply post_injective (insert_injective ρ)
  rw [← C.lift_insert,C.connect_lift ρ hx,C.square,map_zero]

theorem connect_onto (h : C.Resolves) {n : ℕ} {u : C.idx (n+2) → A}
    (hu : C.d ρ (n+2) u = 0) :
    ∃ x z, C.d (shift ρ) (n+1) x = 0 ∧ C.connect n x + C.d ρ (n+1) z = u := by
  obtain ⟨y,hy⟩ := h A n (post (insert ρ) u) (by rw [C.lift_insert,hu,map_zero])
  have hx : C.d (shift ρ) (n+1) (post (erase ρ) y) = 0 := by
    rw [C.lift_erase,hy,post_insert]
  refine ⟨_,post (unit R G A) y,hx,?_⟩
  apply post_injective (insert_injective ρ)
  rw [map_add,← C.lift_insert,C.connect_lift ρ hx,← map_add,← hy]
  exact congrArg _ (funext fun i => reconstruct ρ (y i))

theorem connect_exact {n : ℕ} {x : C.idx (n+1) → Off G → A}
    (hx : C.d (shift ρ) (n+1) x = 0) :
    (∃ z, C.d ρ (n+1) z = C.connect n x) ↔
    ∃ y, C.d (coind R G A) (n+1) y = 0 ∧ post (erase ρ) y = x := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨post (extend R) x - post (insert ρ) z,?_,?_⟩
    · rw [map_sub,C.lift_insert,hz,C.connect_lift ρ hx,sub_self]
    rw [map_sub,post_extend,post_insert,sub_zero]
  rintro ⟨y,hy,he⟩
  let w := post (extend R) x - y
  have hw : post (erase ρ) w = 0 := by
    unfold w
    rw [map_sub,post_extend,he,sub_self]
  refine ⟨post (unit R G A) w,post_injective (insert_injective ρ) ?_⟩
  rw [← C.lift_insert,post_kernel ρ hw,C.connect_lift ρ hx]
  unfold w
  rw [map_sub,hy,sub_zero]

end Model

end
end CommutingLifts.LieVertices.Higher
