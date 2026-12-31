module

public import CommutingLifts.LieVerticesYoungLieCompression
public import Mathlib.Algebra.Lie.Free

/-!
# The intrinsic multidegree of the abstract free Lie algebra
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical TensorProduct

variable {A D R : Type} [CommRing R] {w : A → Multiset D} {α β : Multiset D} {x : A}

/-- Generated solely by the letters, linear combinations of equal weight,
and brackets adding weights. No associative realization enters this definition. -/
inductive Generated (R : Type) [CommRing R] (w : A → Multiset D) :
    Multiset D → FreeLieAlgebra R A → Prop
  | letter (a : A) : Generated R w (w a) (FreeLieAlgebra.of R a)
  | zero (α : Multiset D) : Generated R w α 0
  | add {α : Multiset D} {u v : FreeLieAlgebra R A} :
      Generated R w α u → Generated R w α v → Generated R w α (u+v)
  | scale (r : R) {α : Multiset D} {u : FreeLieAlgebra R A} :
      Generated R w α u → Generated R w α (r • u)
  | lie {α β : Multiset D} {u v : FreeLieAlgebra R A} :
      Generated R w α u → Generated R w β v → Generated R w (α+β) ⁅u,v⁆

def freePiece (R : Type) [CommRing R] (w : A → Multiset D) (α : Multiset D) :
    Submodule R (FreeLieAlgebra R A) where
  carrier := {u | Generated R w α u}
  zero_mem' := .zero α
  add_mem' := .add
  smul_mem' r _ := .scale r

theorem free_mem (u : FreeLieAlgebra R A) :
    u ∈ freePiece R w α ↔ Generated R w α u := Iff.rfl

def readFree (R A : Type) [CommRing R] : FreeLieAlgebra R A →ₗ⁅R⁆ W R A :=
  FreeLieAlgebra.lift R (X R)

theorem readFree_letter (a : A) : readFree R A (FreeLieAlgebra.of R a) = X R a :=
  FreeLieAlgebra.lift_of_apply _ _

theorem readFree_lie (u v : FreeLieAlgebra R A) :
    readFree R A ⁅u,v⁆ = bracket (readFree R A u) (readFree R A v) :=
  (readFree R A).map_lie _ _

theorem readFree_generated {u : FreeLieAlgebra R A} (hu : Generated R w α u) :
    readFree R A u ∈ ordinary R w α := by
  induction hu with
  | letter => rw [readFree_letter]; exact X_ordinary _ _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | scale _ _ h => rw [map_smul]; exact smul_mem _ _ h
  | lie _ _ ha hb => rw [readFree_lie]; exact ordinary_bracket ha hb

theorem lift_comb (R : Type) [CommRing R] (w : A → Multiset D) (v : List A) :
    ∃ u, Generated R w (degree w v) u ∧ readFree R A u = comb R v := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨0,.zero _,map_zero _⟩
  | append_singleton v a ih =>
    by_cases h : v = []
    · subst v
      rw [List.nil_append,degree_cons,degree_nil,add_zero]
      exact ⟨_,.letter a,readFree_letter a⟩
    obtain ⟨u,hu,he⟩ := ih
    rw [degree_append,degree_cons,degree_nil,add_zero,comb_concat h]
    refine ⟨_,.lie hu (.letter a),?_⟩
    rw [readFree_lie,he,readFree_letter]

theorem readFree_image (R : Type) [CommRing R] (w : A → Multiset D) (α : Multiset D) :
    (freePiece R w α).map (readFree R A).toLinearMap = ordinary R w α := by
  apply le_antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact readFree_generated hu
  refine span_le.mpr ?_
  rintro _ ⟨v,hv,rfl⟩
  change degree w v = α at hv
  subst α
  obtain ⟨u,hu,he⟩ := lift_comb R w v
  exact ⟨u,hu,he⟩

end
end CommutingLifts.LieVertices.Young
