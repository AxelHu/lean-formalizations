module
public import CommutingLifts.LieVerticesTransposeMatching
public import CommutingLifts.LieVerticesPermutationEnd

/-!
# Lift the fixed complex comparison from cochains to actual flag chains
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction Cancellation MulAction Matrix
namespace Flags.Symmetry
variable {D G : Type} [Lattice D] [BoundedOrder D] [Fintype D] [Group G]
    [Symmetry G D] (K : Type) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : Subgroup G} (hp : IsPGroup p P)

omit [Fintype D] in
theorem boundaries_fixed (g : G) (i j : Full D) :
    (mat D K)ᵀ (g • i) (g • j) = (mat D K)ᵀ i j := matrix K g j i

abbrev chains (D G : Type) [Lattice D] [BoundedOrder D] [Fintype D] [Group G]
    [Symmetry G D] :=
  outer (d := (mat D K)ᵀ) (boundaries_fixed (G := G) K)
    (Morse.Matching.transpose_sq (square K _ _))

abbrev fixedChains (D : Type) [Lattice D] [BoundedOrder D] [Fintype D] [Symmetry G D] :=
  inner hp (d := (mat D K)ᵀ) (boundaries_fixed (G := G) K)
    (Morse.Matching.transpose_sq (square K _ _))

omit [Fintype D] in
theorem chain_step : Step (fun i : Full D => - -rank i) (mat D K)ᵀ :=
  Morse.Matching.transpose_step (homogeneous K)

include hp in
theorem fixed_homology {n : ℤ} (a : Rule (⊥ : stable P D) ⊤) (ha : a.Single n) :
    Concentrated (fun i : fixedPoints P (Full D) => - -rank i.val)
      (restriction P (mat D K)ᵀ) (- -n) := by
  apply (restricted_matching K a ha).reverse.concentrated
  · apply Morse.Matching.transpose_step
    exact fun i j => homogeneous K i.val j.val
  · exact Morse.Matching.transpose_sq (restricted_square hp (matrix (G := G) K) (square K _ _))

variable [Fintype G]
    (all : ∀ Q ≤ P, Admits (stable Q D))

include all in
theorem chain_model :
    Nonempty (Model K P (chains K D G).asModule (fixedChains K hp D).asModule) := by
  apply homology_model hp (boundaries_fixed (G := G) K) _
    (fun g : P => fun i => congrArg (fun t => - -t) (grades g.val i)) (chain_step K)
  intro Q le
  obtain ⟨a,n,h⟩ := all Q le
  exact ⟨_,fixed_homology K (hp.to_le le) a h⟩

include hp all in
theorem chain_endo :
    EndoPermutation K P (chains K D G).asModule := by
  apply permuted_end hp (boundaries_fixed (G := G) K) _
    (fun g : P => fun i => congrArg (fun t => - -t) (grades g.val i)) (chain_step K) _
    (chains K D G).asModuleEquiv.symm
  · intro g
    refine ⟨1,one_ne_zero,?_⟩
    rw [one_smul]
    exact rho_read (toPermHom G (Full D)) (boundaries_fixed (G := G) K)
      (Morse.Matching.transpose_sq (square K _ _)) g
  · intro Q le
    obtain ⟨a,n,h⟩ := all Q le
    exact ⟨_,fixed_homology K (hp.to_le le) a h⟩

end Flags.Symmetry

end LieVertices

end
end CommutingLifts
