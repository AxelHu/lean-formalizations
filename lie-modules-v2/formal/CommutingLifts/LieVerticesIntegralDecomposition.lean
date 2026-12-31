module
public import CommutingLifts.LieVerticesIntegralLiftForm

/-!
# Prime-local restriction of the Lie lattice, with all multiplicities.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms MapLift Dynkin Counting Flags.Partition
open scoped Source.Elementary
namespace LieLattice

variable {n p : ℕ} [Fact p.Prime] {T : Subgroup (Sn n)} {P : Subgroup T}
    (s : Supported P (Letter n) p) (hn : 1 ≤ n)

include hn in
/-- A simultaneous restriction over the local ring and its residue field.
    The coordinates are compared on every local vector and every coset. -/
theorem integral (gp : IsPGroup p T) :
    ∃ (J : Type) (_ : Fintype J) (B : J → Subgroup T)
      (h : ∀ j, Supported (B j) (Letter n) p),
      Copies p (Letter n) B (localSize p n) ∧
      ∃ (D : Form h (ZMod p)) (U : Form h (Zp p)), ∀ y j t,
        (D.e (lieResidue p n y) j).val t =
          affineResidue (elementary (h j)) ((U.e y j).val t) := by
  obtain ⟨J,fi,B,h,hc,⟨d⟩⟩ := field_parts (ZMod p) gp hn
  let D := fromPartition h (ZMod p) d
  exact ⟨J,fi,B,h,hc,D,lift_form hn h D⟩

include hn in
theorem restriction (gp : IsPGroup p T) :
    ∃ (J : Type) (_ : Fintype J) (B : J → Subgroup T)
      (h : ∀ j, Supported (B j) (Letter n) p),
      Nonempty (Form h (Zp p)) ∧
      ∀ V : Subgroup T, Supported V (Letter n) p →
        multiplicity B V =
          (localSize p n (Flags.Flat.Shift.height p V) - (p - 1) *
            (nextLevel p (Letter n) V).card * localSize p n (Flags.Flat.Shift.height p V + 1)) /
              Nat.card (Actual.Weyl V) := by
  obtain ⟨J,fi,B,h,hc,_,U,_⟩ := integral hn gp
  exact ⟨J,fi,B,h,⟨U⟩,fun V hv => hc.quotient h hv⟩

end LieLattice

end LieVertices

end
end CommutingLifts
