module
public import CommutingLifts.LieVerticesCapSelect

/-!
# The affine homology module is an actual source of every Lie summand at its vertex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual Dynkin
open Flags Flags.Symmetry
open scoped Flags.Partition

namespace Source
variable (K : Type) [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p]
  {P : Subgroup (Sn n)} (gp : IsPGroup p P)

open Actual.Restriction

variable {U : Type} [AddCommGroup U] [Module K U]
  [Module (MonoidAlgebra K (Sn n)) U] [IsScalarTower K (MonoidAlgebra K (Sn n)) U]

include gp in
theorem source (hn : 1 ≤ n)
    (r : Retract (MonoidAlgebra K (Sn n)) (lie K n) U)
    (hi : Indecomposable (MonoidAlgebra K (Sn n)) U)
    (hv : Vertex K P U) :
    (∀ (g : P) (x : Letter n), g • x = x → g = 1) ∧
    ∃ h : Elementary P p,
      Indecomposable (MonoidAlgebra K P) (h.affine K) ∧
      Vertex K (⊤ : Subgroup P) (h.affine K) ∧
      Nonempty (Retract (MonoidAlgebra K P) (Restriction.restrict K P U) (h.affine K)) ∧
      InInduction K P U (h.affine K) := by
  have hs := Partition.necessary K gp hn r hi hv
  let h : Elementary P p := ⟨hs.1,hs.2.1⟩
  obtain ⟨a⟩ := realized K gp hn
  let c := Restriction.canonical K P U
  let : FiniteDimensional K U := Module.Finite.of_injective (r.i.restrictScalars K)
    (Function.LeftInverse.injective r.left)
  let : FiniteDimensional K (Restriction.restrict K P U) := Module.Finite.of_injective
    c.iso.toLinearMap c.iso.injective
  obtain ⟨hn',hv'⟩ := h.indecomposable K
  refine ⟨hs.2.2,h,hn',hv',c.named ?_ hi hv⟩
  intro W t hw ht
  exact h.identify K ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩ hs.2.2
    ((a.take c r).comp t) hw ht

end Source

end LieVertices

end
end CommutingLifts
