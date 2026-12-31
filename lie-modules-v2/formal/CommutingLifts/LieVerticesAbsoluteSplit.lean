module
public import CommutingLifts.LieVerticesAbsoluteSplitExpansion
public import CommutingLifts.LieVerticesAbsoluteSplitEnds

/-!
# Absolute indecomposability from a split local endomorphism ring
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AbsoluteSplit
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct CycleCount

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (K : Type) [Field K] [Algebra k K] (ρ : Representation k G V)

open Actual

variable [Module.Finite k V]
    (hi : Indecomposable (MonoidAlgebra k G) ρ.asModule)
    (hs : ∀ f : Module.End (MonoidAlgebra k G) ρ.asModule,
      ∃ a : k, ¬ IsUnit (f - a • 1))

include hi hs in
/-- The scalar residue hypothesis persists after extending the original endomorphisms. -/
theorem scalar_mod_radical (f : EndG ρ) :
    ∃ a : K, extend K ρ f - a • 1 ∈ spread K (extend K ρ) (Ring.jacobson (EndG ρ)) := by
  have : Nontrivial V := hi.1
  let := LocalSplit.finite_end ρ
  let := IsArtinianRing.of_finite k (EndG ρ)
  let := LocalSplit.local_ring ρ (LocalSplit.field ρ hi)
  obtain ⟨a,ha⟩ := hs f
  refine ⟨algebraMap k K a,?_⟩
  have hj := in_spread (B := Module.End K (K ⊗[k] V)) K (extend K ρ)
    (radical_of_nonunit (E := EndG ρ) ha)
  rw [map_sub] at hj
  rw [← extend_scalar K ρ a]
  exact hj

include hi hs in
/-- Every intertwiner after base change differs from a scalar by a nilpotent. -/
theorem scalar_nilpotent (u : Module.End K (K ⊗[k] V))
    (hu : u ∈ MapLift.hom (baseRep K ρ) (baseRep K ρ)) :
    ∃ a : K, IsNilpotent (u - a • 1) := by
  let := LocalSplit.finite_end ρ
  let := IsArtinianRing.of_finite k (EndG ρ)
  let b := Free.chooseBasis k K
  obtain ⟨s,f,he⟩ := finite_sum b ρ u hu
  exact perturbation_of_sum K (extend K ρ) (scalar_mod_radical K ρ hi hs) s b f u he

include hi hs in
theorem local_extension : LocalSplit.Local (baseRep K ρ) := by
  intro u hu
  obtain ⟨a,ha⟩ := scalar_nilpotent K ρ hi hs u hu
  exact linear_alternative K ha

include hi hs in
/-- A finite dimensional indecomposable representation whose endomorphisms
are scalar modulo nonunits remains indecomposable over every extension field.
Neither the extension degree nor the group needs to be finite. -/
theorem indecomposable :
    Indecomposable (MonoidAlgebra K G) (baseRep K ρ).asModule := by
  have : Nontrivial V := hi.1
  let v := Free.chooseBasis k V
  obtain ⟨i⟩ := v.index_nonempty
  have : Nontrivial (K ⊗[k] V) := ⟨⟨_,0,(v.baseChange K).ne_zero i⟩⟩
  exact LocalSplit.indecomposable _ (local_extension K ρ hi hs)

end
end CommutingLifts.LieVertices.AbsoluteSplit
