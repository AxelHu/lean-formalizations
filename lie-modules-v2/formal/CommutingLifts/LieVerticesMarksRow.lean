module
public import CommutingLifts.LieVerticesMarksNested
public import CommutingLifts.LieVerticesMarksRealize

/-!
# The exact row of the mark equation for the restricted Lie module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Dynkin
open Flags Flags.Symmetry Flags.Partition Flags.Partition.Normal Small.Bounds
open scoped Flags.Partition

namespace Marks
open Flags.Flat Flags.Flat.Shift
variable {n p : ℕ} [hp : Fact p.Prime] {T : Subgroup (Sn n)}
    (K : Type) [Field K] [CharP K p] {V : Subgroup T}

theorem count_rank {G : Type} [Group G] [Finite G] (gv : IsPGroup p G) :
    Nat.card G = p ^ (height p G) := by
  obtain ⟨j,hj⟩ := gv.exists_card_eq
  rw [Flags.Flat.Shift.height,hj,Nat.log_pow hp.out.one_lt]

theorem row (hn : 1 ≤ n) (h : Supported V (Letter n) p) :
    p ^ (height p V) ∣ n ∧
    finrank K (fixedH K V (Letter n)) =
      p ^ ((height p V).choose 2) *
        ((p ^ (height p V)) ^ (n / p ^ (height p V) - 1) *
          (n / p ^ (height p V) - 1).factorial) := by
  let P := V.map T.subtype
  let b := height p V
  let gv := (Source.Elementary.mk h.1 h.2.1).pgroup
  have gp : IsPGroup p P := gv.of_equiv (flat V)
  have hs := flat_support V h
  have ha : Nat.card P = p ^ b := (Nat.card_congr (flat V).toEquiv).symm.trans (count_rank gv)
  have hn' := letters hs
  rw [ha] at hn'
  have hd : n / p ^ b = Nat.card (Index P (Letter n)) :=
    Nat.div_eq_of_eq_mul_right (pow_pos hp.out.pos _) hn'
  refine ⟨⟨_,hn'⟩,?_⟩
  rw [(flat_homology V K (X := Letter n)).finrank_eq]
  change finrank K (fixedH K P (Letter n)) =
    p ^ (b.choose 2) * ((p ^ b) ^ (n / p ^ b - 1) * (n / p ^ b - 1).factorial)
  have e : finrank K (localRep K gp).asModule = finrank K (fixedH K P (Letter n)) :=
    (localRep K gp).asModuleEquiv.finrank_eq
  rw [← e,sharp gp hs K hn ha,ha,stair_eq,hd]
  ac_rfl

end Marks

end LieVertices

end
end CommutingLifts
