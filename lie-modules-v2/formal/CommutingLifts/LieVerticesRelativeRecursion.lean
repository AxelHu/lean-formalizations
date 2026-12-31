module
public import CommutingLifts.LieVerticesRelativeLabels

/-!
# The affine short exact sequence indexed by pairs (direction, coset)
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]


variable [Fintype (Space K V)]

@[instance_reducible] def labelIndex (h : U ≤ m.plane) (hu : finrank K U = 1) : Fintype (m.Labels U) :=
  Fintype.ofEquiv _ (m.sections h hu).symm

def readCosets (R : Type) [CommRing R] (h : U ≤ m.plane) (hu : finrank K U = 1) :
    m.affine R →ₗ[R] (m.Labels U → m.smaller R U) :=
  (LinearEquiv.funCongrLeft R (m.smaller R U) (m.sections h hu)).toLinearMap.comp
    (restrictLine R R (cut_of_line hu) (show toDual m.plane ≤ toDual U from h))

theorem readCosets_apply {R : Type} [CommRing R] (h : U ≤ m.plane) (hu : finrank K U = 1)
    (f : m.affine R) (c : m.Labels U) {s : List (Space K V)} (hs : Inside (toDual U) s) :
    (m.readCosets R h hu f c).val s =
      f.val ((m.sections h hu c).val :: raiseBy (m.sections h hu c).val s) :=
  restrict_formula (cut_of_line hu) (show toDual m.plane ≤ toDual U from h) f _ hs

theorem cosets_injective (R : Type) [CommRing R] (h : U ≤ m.plane) (hu : finrank K U = 1) :
    Function.Injective (m.readCosets R h hu) :=
  (LinearEquiv.funCongrLeft R (m.smaller R U) (m.sections h hu)).injective.comp
    (restrict_injective R R (cut_of_line hu) (show toDual m.plane ≤ toDual U from h))

theorem cosets_natural {R : Type} [CommRing R] (h : U ≤ m.plane) (hu : finrank K U = 1)
    (v : m.plane) (f : m.affine R) (c : m.Labels U) :
    m.readCosets R h hu ((m.translation v).pull R R f) c =
      ((m.translation v).lower (m.stable h v)).pull R R
        (m.readCosets R h hu f (m.shiftLabel U v c)) := by
  let i := restrictLine R R (cut_of_line hu) (show toDual m.plane ≤ toDual U from h)
  change i _ (m.sections h hu c) =
    ((m.translation v).lower (m.stable h v)).pull R R (i f (m.sections h hu (m.shiftLabel U v c)))
  rw [m.label_action]
  exact (m.translation v).restrict_natural (m.stable h v) (cut_of_line hu)
    (show toDual m.plane ≤ toDual U from h) f _

variable [Fintype (m.Labels U)]

def sumCosets (R : Type) [CommRing R] (U : Submodule K V) [Fintype (m.Labels U)] :
    (m.Labels U → m.smaller R U) →ₗ[R] m.smaller R U where
  toFun g := ∑ c, g c
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum]

theorem sumCosets_natural {R : Type} [CommRing R] (h : U ≤ m.plane) (v : m.plane)
    (g : m.Labels U → m.smaller R U) :
    m.sumCosets R U (fun c => ((m.translation v).lower (m.stable h v)).pull R R
      (g (m.shiftLabel U v c))) =
    ((m.translation v).lower (m.stable h v)).pull R R (m.sumCosets R U g) := by
  let a := ((m.translation v).lower (m.stable h v)).pull R R
  change (∑ c, a (g (m.shiftLabel U v c))) = a (∑ c, g c)
  rw [← map_sum,Equiv.sum_comp]

theorem sumCosets_surjective (R : Type) [CommRing R] (h : U ≤ m.plane) (hu : finrank K U = 1) :
    Function.Surjective (m.sumCosets R U) := by
  obtain ⟨l⟩ := (cut_of_line hu).has_point
  let c := (m.sections h hu).symm l
  intro a
  exact ⟨fun t => if t = c then a else 0, show (∑ t, if t = c then a else 0) = a by simp⟩

theorem cosets_exact (R : Type) [CommRing R] (h : U ≤ m.plane) (hu : finrank K U = 1) :
    Function.Exact (m.readCosets R h hu) (m.sumCosets R U) := by
  intro g
  let e := m.sections h hu
  let i := restrictLine R R (cut_of_line hu) (show toDual m.plane ≤ toDual U from h)
  have he := recursion R R (cut_of_line hu) (show toDual m.plane ≤ toDual U from h)
    (fun l => g (e.symm l))
  change (∑ l, g (e.symm l)) = 0 ↔ _ at he
  rw [Equiv.sum_comp] at he
  change (∑ c, g c) = 0 ↔ _
  rw [he]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,?_⟩
    funext c
    change i f (e c) = g c
    exact (congrFun hf (e c)).trans (congrArg g (e.symm_apply_apply c))
  · rintro ⟨f,rfl⟩
    refine ⟨f,?_⟩
    funext l
    change i f l = i f (e (e.symm l))
    rw [e.apply_symm_apply]

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
