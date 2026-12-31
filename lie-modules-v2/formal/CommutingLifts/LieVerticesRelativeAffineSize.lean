module
public import CommutingLifts.LieVerticesRelativeRealization
public import CommutingLifts.LieVerticesRelativeFlagClass
public import CommutingLifts.LieVerticesAffineDimension

/-!
# Comparison with the dimension of the matched affine flag complex
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]


open scoped Flags.Flat

theorem shift_product (q a : ℕ) :
    (∏ j ∈ Ico 1 (a+1), (q^j-1)) = Flags.Flat.size q a := by
  induction a with
  | zero => simp [Flags.Flat.size]
  | succ a ih =>
    rw [prod_Ico_succ_top (by omega : 1 ≤ a+1),ih]
    exact (prod_range_succ (fun j => q ^ (j+1) - 1) a).symm

theorem rank (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial R] :
    finrank R (M p R V) = Flags.Flat.size (Fintype.card (ZMod p)) (finrank (ZMod p) V) := by
  change finrank R (relative R (standard (ZMod p) V).plane) = _
  rw [relative_rank,(parameter p V).finrank_eq.symm,Module.finrank_prod,Module.finrank_self,
    add_comm 1,Nat.add_sub_cancel_left,shift_product]

abbrev H (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] :=
  Differential.Homology (FlagView.differential (AffineSubspace (ZMod p) V) K)

theorem matching_rank (K : Type) [Field K] (s : Flags.Flat.Shift G V) :
    finrank K (M p K V) = finrank K (H p K V) := by
  have h := s.same_dimension (p := p) K
  rw [(s.homology (p := p) K).asModuleEquiv.finrank_eq,
    (s.rho (ZMod p) K).asModuleEquiv.finrank_eq] at h
  exact (rank p K V).trans ((Flags.Flat.dimension K).symm.trans h.symm)

end Affine

end
end CommutingLifts.LieVertices.Relative
