module
public import CommutingLifts.LieVerticesTranslationDiagonal

/-!
# The normalizer map carries precisely the diagonal subgroup to the vertex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Actual Equiv
namespace Flags.Partition.Normal.Grid
variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ}

variable (s : Supported P X p) (B : Grid P X)

theorem diagonal_at (h : P) :
    (B.normalizer s ⟨fun _ => h,1⟩).val = h.val := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨g,i⟩,rfl⟩ := B.e.surjective x
  rw [normalizer_apply,realize_at]
  exact B.step h g i

theorem diagonal_iff (z : Blocks P) :
    B.normalizer s z ∈ P.subgroupOf (NormGroup P) ↔ erase s z = 1 := by
  rw [erase_one]
  constructor
  · intro hz
    let h : P := ⟨(B.normalizer s z).val,Subgroup.mem_subgroupOf.mp hz⟩
    have he : z = ⟨fun _ => h,1⟩ :=
      (B.normalizer s).injective (Subtype.ext (B.diagonal_at s h).symm)
    rw [he]
    exact ⟨⟨h,fun _ => rfl⟩,rfl⟩
  · rintro ⟨⟨h,hh⟩,hd⟩
    have he : z = ⟨fun _ => h,1⟩ := SemidirectProduct.ext (funext hh) hd
    rw [he]
    apply Subgroup.mem_subgroupOf.mpr
    rw [diagonal_at]
    exact h.property

def readBlock : NormGroup P →* ModBlocks s :=
  (erase s).comp (B.normalizer s).symm.toMonoidHom

theorem readBlock_ker : (B.readBlock s).ker = P.subgroupOf (NormGroup P) := by
  ext g
  obtain ⟨z,rfl⟩ := (B.normalizer s).surjective g
  rw [MonoidHom.mem_ker,readBlock,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply,diagonal_iff]

def quotientRead : Weyl P →* ModBlocks s :=
  QuotientGroup.lift _ (B.readBlock s) (B.readBlock_ker s).ge

theorem read_erase (z : Blocks P) :
    B.quotientRead s (toWeyl P (B.normalizer s z)) = erase s z := by
  change erase s ((B.normalizer s).symm (B.normalizer s z)) = _
  rw [MulEquiv.symm_apply_apply]

theorem quotientRead_bijective : Function.Bijective (B.quotientRead s) := by
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective w
    apply (QuotientGroup.eq_one_iff g).mpr
    rw [← B.readBlock_ker s]
    exact hw
  · intro w
    obtain ⟨z,rfl⟩ := erase_onto s w
    exact ⟨_,B.read_erase s z⟩

def weylBlocks : Weyl P ≃* ModBlocks s :=
  MulEquiv.ofBijective _ (B.quotientRead_bijective s)

theorem weylBlocks_apply (z : Blocks P) :
    B.weylBlocks s (toWeyl P (B.normalizer s z)) = erase s z := B.read_erase s z

end Flags.Partition.Normal.Grid

end LieVertices

end
end CommutingLifts
