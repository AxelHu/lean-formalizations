module

public import CommutingLifts.LieVerticesHigherComplementsUnique

/-!
# The graph parametrization as an actual equivalence of index sets
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line

variable {G B : Type} [Group G] [CommGroup B]

def graph (φ : G →* B) : Complements G B :=
  ⟨(label φ).ker,(unique_iff _).mpr fun x =>
    ⟨φ x,(kernel φ _).mpr rfl,fun _ h => (kernel φ _).mp h⟩⟩

def slope (D : Complements G B) : G →* B :=
  let h := (unique_iff D.val).mp D.property
  { toFun := fun x => (h x).exists.choose
    map_one' := (h 1).unique (h 1).exists.choose_spec D.val.one_mem
    map_mul' := fun x y => (h (x*y)).unique (h (x*y)).exists.choose_spec
      (D.val.mul_mem (h x).exists.choose_spec (h y).exists.choose_spec) }

theorem slope_mem (D : Complements G B) (x : G) : (x,slope D x) ∈ D.val :=
  ((unique_iff D.val).mp D.property x).exists.choose_spec

def enumerate : (G →* B) ≃ Complements G B where
  toFun := graph
  invFun := slope
  left_inv φ := MonoidHom.ext fun x => (kernel φ _).mp (slope_mem (graph φ) x)
  right_inv D := by
    apply Subtype.ext
    ext z
    change z ∈ (label (slope D)).ker ↔ z ∈ D.val
    rw [kernel]
    constructor
    · intro h
      exact (show (z.1,z.2) ∈ D.val by rw [h]; exact slope_mem D _)
    intro h
    exact ((unique_iff D.val).mp D.property z.1).unique h (slope_mem D _)

end Line

end
end CommutingLifts.LieVertices.Higher
