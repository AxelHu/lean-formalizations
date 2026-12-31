module
public import CommutingLifts.LieVerticesFreeMultidegree
public import CommutingLifts.LieVerticesYoungActual

/-!
# Renaming the generators is precisely the symmetric group action used in the classification
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Dynkin Word Smith MonoidAlgebra
namespace Multilinear

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

open Young
attribute [local instance 100] LieRing.ofAssociativeRing

def letters (R : Type) [CommRing R] (g : Sn n) :
    FreeLieAlgebra R (Letter n) →ₗ⁅R⁆ FreeLieAlgebra R (Letter n) :=
  FreeLieAlgebra.lift R (fun a => FreeLieAlgebra.of R (g a))

theorem on_letter (g : Sn n) (a : Letter n) :
    letters R g (FreeLieAlgebra.of R a) = FreeLieAlgebra.of R (g a) :=
  FreeLieAlgebra.lift_of_apply _ _

theorem read_letters (g : Sn n) (v : FreeLieAlgebra R (Letter n)) :
    readFree R _ (letters R g v) = Word.subst g (readFree R _ v) := by
  have e : (readFree R _).comp (letters R g) =
      (Word.subst g).toLieHom.comp (readFree R _) := by
    apply FreeLieAlgebra.hom_ext
    intro b
    rw [LieHom.comp_apply,LieHom.comp_apply,on_letter,readFree_letter,readFree_letter,
      AlgHom.toLieHom_apply]
    exact (subst_word g [b]).symm
  exact DFunLike.congr_fun e v

theorem identify_action (hn : 1 ≤ n) (g : Sn n) (v : ideal (element R n)) :
    (identify R hn (lieRep R n g v)).val = letters R g (identify R hn v).val := by
  apply readFree_injective
  rw [identify_read,word_move,read_letters,identify_read]

theorem preserved (hn : 1 ≤ n) (g : Sn n) {v} (hv : v ∈ piece R n) :
    letters R g v ∈ piece R n := by
  obtain ⟨x,h⟩ := (identify R hn).surjective ⟨v,hv⟩
  have he : (identify R hn x).val = v := congrArg Subtype.val h
  rw [← he,← identify_action]
  exact Subtype.property _

def action (R : Type) [CommRing R] (hn : 1 ≤ n) : Representation R (Sn n) (piece R n) where
  toFun g := (letters R g).toLinearMap.restrict (fun _ => preserved hn g)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (identify R hn).surjective x
    apply Subtype.ext
    change letters R 1 (identify R hn y).val = (identify R hn y).val
    rw [← identify_action,map_one,one_apply_eq_self]
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (identify R hn).surjective x
    apply Subtype.ext
    change letters R (g*k) (identify R hn y).val =
      letters R g (letters R k (identify R hn y).val)
    rw [← identify_action,← identify_action,← identify_action,map_mul,mul_apply_eq_comp]

theorem equivariant (hn : 1 ≤ n) (g : Sn n) (v : ideal (element R n)) :
    identify R hn (lieRep R n g v) = action R hn g (identify R hn v) :=
  Subtype.ext (identify_action hn g v)

variable (K : Type) [Field K]

def field (hn : 1 ≤ n) : lie K n ≃ₗ[K] piece K n :=
  let e : lie K n ≃ₗ[K] ideal (element K n) :=
    { toFun := fun x => ⟨x.val,(vector_mem _).mpr x.property⟩
      invFun := fun x => ⟨x.val,(vector_mem _).mp x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  e.trans (identify K hn)

theorem field_equivariant (hn : 1 ≤ n) (g : Sn n) (x : lie K n) :
    field K hn (Actual.act K (Sn n) _ g x) = action K hn g (field K hn x) :=
  equivariant hn g (⟨x.val,(vector_mem _).mpr x.property⟩ : ideal (element K n))

end Multilinear

end LieVertices

end
end CommutingLifts
