module

public import CommutingLifts.LieVerticesCycloQuotLayers

/-!
# Coordinate reduction of a finite free integer lattice
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycloQuot
noncomputable section

open Module Finset
open scoped Classical

variable {R : Type*} [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R]

def coords (R : Type*) [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R] :
    R ≃ₗ[ℤ] (Fin (finrank ℤ R) → ℤ) := (finBasis ℤ R).equivFun

def modCoords (p : ℕ) (x : R) : Fin (finrank ℤ R) → ZMod p :=
  fun i => (coords R x i : ZMod p)

theorem coords_multiple (p : ℕ) (x : R) :
    coords R ((p : R) * x) = (p : ℤ) • coords R x := by
  rw [← nsmul_eq_mul,map_nsmul,Nat.cast_smul_eq_nsmul]

theorem coords_eq (p : ℕ) (x y : R) :
    modCoords p x = modCoords p y ↔ reduce (p : R) x = reduce (p : R) y := by
  rw [eq_comm,funext_iff,reduce_eq]
  simp only [modCoords,ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    choose t ht using h
    refine ⟨(coords R).symm t,?_⟩
    apply (coords R).injective
    rw [map_sub,coords_multiple,LinearEquiv.apply_symm_apply]
    exact funext ht
  rintro ⟨z,hz⟩ i
  have he := congrArg (coords R) hz
  rw [map_sub,coords_multiple] at he
  exact ⟨coords R z i,congrFun he i⟩

theorem coords_surjective (p : ℕ) : Function.Surjective (modCoords (R := R) p) := by
  intro t
  choose v hv using fun i => ZMod.intCast_surjective (t i)
  refine ⟨(coords R).symm v,?_⟩
  funext i
  rw [modCoords,LinearEquiv.apply_symm_apply,hv]

def latticeEquiv (p : ℕ) :
    Principal (p : R) ≃ (Fin (finrank ℤ R) → ZMod p) :=
  Equiv.ofBijective (fun x => modCoords p (liftDigit x)) (by
    constructor
    · intro x y h
      have he := (coords_eq p _ _).mp h
      rwa [lift_spec,lift_spec] at he
    intro t
    obtain ⟨x,rfl⟩ := coords_surjective (R := R) p t
    exact ⟨reduce (p : R) x,(coords_eq p _ _).mpr (lift_spec _)⟩)

theorem lattice_card (R : Type*) [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (p : ℕ) : Nat.card (Principal (p : R)) = p ^ finrank ℤ R := by
  rw [Nat.card_congr (latticeEquiv (R := R) p),Nat.card_fun,Nat.card_zmod,Nat.card_fin]

end
end CommutingLifts.LieVertices.CycloQuot
