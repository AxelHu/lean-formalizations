module

public import CommutingLifts.LieVerticesStandardColumnsDetect
public import CommutingLifts.LieVerticesPolytabloidSingular

/-!
# Distinct regular shapes give nonisomorphic simple quotients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t u : Tableau n) (K : Type) [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p]

/-- A regular simple subquotient of a tabloid module must have dominant shape. -/
theorem dominates_of_subquotient (hw : Antitone t.width) (h : t.Regular p)
    (S : Submodule (GroupRing K n) (u.Space K))
    (f : S →ₗ[GroupRing K n] t.SimpleQuot K) (hf : Function.Surjective f) :
    t.Dominates u := by
  by_contra hd
  obtain ⟨x, hx⟩ := t.alt_detects K p h
  obtain ⟨y, rfl⟩ := hf x
  have hz : t.alt K • y = 0 := Subtype.ext (t.alt_zero_of_not_dominates K u hw hd y.val)
  exact hx (by rw [← map_smul, hz, map_zero])

theorem parts_eq_of_iso (ht : Antitone t.width) (hu : Antitone u.width)
    (h : t.Regular p) (e : t.SimpleQuot K ≃ₗ[GroupRing K n] u.SimpleQuot K) :
    t.part = u.part := by
  have he : u.Regular p := by
    apply (u.nontrivial_iff_regular K p).mp
    let _ := t.regular_nontrivial K p h
    exact e.injective.nontrivial
  exact t.part_eq_of_dominates (t.dominates_of_embedding K p u ht h e.toLinearMap e.injective)
    (u.dominates_of_embedding K p t hu he e.symm.toLinearMap e.symm.injective)

theorem distinct (ht : Antitone t.width) (hu : Antitone u.width)
    (h : t.Regular p) (hn : t.part ≠ u.part) :
    ¬Nonempty (t.SimpleQuot K ≃ₗ[GroupRing K n] u.SimpleQuot K) :=
  fun ⟨e⟩ => hn (t.parts_eq_of_iso u K p ht hu h e)

private theorem length_le {w v : List ℕ} (hs : w.sum = n) (hs' : v.sum = n)
    (hw : ∀ i, 0 < w.get i) (he : (ofList w hs).part = (ofList v hs').part) :
    w.length ≤ v.length := by
  by_contra! h
  have hh := congrFun he v.length
  change (if h : v.length < w.length then w.get ⟨v.length, h⟩ else 0) =
    (if h : v.length < v.length then v.get ⟨v.length, h⟩ else 0) at hh
  rw [dite_eq_left h, dite_eq_right (lt_irrefl _)] at hh
  exact (hw ⟨_, h⟩).ne' hh

theorem list_distinct {w v : List ℕ} (hs : w.sum = n) (hs' : v.sum = n)
    (hw : w.SortedGE) (hv : v.SortedGE) (hw' : ∀ i, 0 < w.get i) (hv' : ∀ i, 0 < v.get i)
    (h : (ofList w hs).Regular p) (hn : w ≠ v) :
    ¬Nonempty ((ofList w hs).SimpleQuot K ≃ₗ[GroupRing K n] (ofList v hs').SimpleQuot K) := by
  apply distinct _ _ K p hw.antitone_get hv.antitone_get h
  intro he
  apply hn
  apply List.ext_get (le_antisymm (length_le hs hs' hw' he) (length_le hs' hs hv' he.symm))
  intro i hi hi'
  have hh := congrFun he i
  change (if h : i < w.length then w.get ⟨i, h⟩ else 0) =
    (if h : i < v.length then v.get ⟨i, h⟩ else 0) at hh
  rw [dite_eq_left hi, dite_eq_left hi'] at hh
  exact hh

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
