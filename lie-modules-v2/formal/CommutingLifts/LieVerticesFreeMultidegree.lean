module
public import CommutingLifts.LieVerticesFreeSpell

/-!
# The integral Dynkin ideal is the intrinsic squarefree component of the free Lie algebra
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

abbrev full (n : ℕ) := (standard n : Multiset (Letter n))

theorem once (i : Letter n) : (full n).count i = 1 :=
  Multiset.count_eq_one_of_mem (show (full n).Nodup from distinct n) (complete i)

abbrev piece (R : Type) [CommRing R] (n : ℕ) := freePiece R singleWeight (full n)

def wordMap (R : Type) [CommRing R] (n : ℕ) :
    ideal (element R n) →ₗ[R] W R (Letter n) :=
  (Multilinear.expand R n).comp (ideal (element R n)).subtype

theorem word_injective (R : Type) [CommRing R] (n : ℕ) :
    Function.Injective (wordMap R n) :=
  (faithful R n).comp Subtype.val_injective

theorem word_move (g : Sn n) (x : ideal (element R n)) :
    wordMap R n (lieRep R n g x) = Word.subst g (wordMap R n x) :=
  rename g x.val

theorem image (R : Type) [CommRing R] (hn : 1 ≤ n) :
    LinearMap.range (wordMap R n) = ordinary R singleWeight (full n) := by
  simp only [ordinary,full,degree_single,Multiset.coe_eq_coe]
  apply le_antisymm
  · rintro _ ⟨⟨y,hy⟩,rfl⟩
    obtain ⟨x,rfl⟩ := hy
    change Multilinear.expand R n (x * element R n) ∈ _
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [rename,expansion R hn,subst_comb]
      exact Submodule.subset_span ⟨_,list_perm g,rfl⟩
    | add x y hx hy => rw [add_mul,map_add]; exact add_mem hx hy
    | smul r x hx => rw [Algebra.smul_mul_assoc,map_smul]; exact Submodule.smul_mem _ _ hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨g,rfl⟩ := realize hv
  refine ⟨⟨_,of R _ g,rfl⟩,?_⟩
  change Multilinear.expand R n (of R _ g * element R n) = _
  rw [rename,expansion R hn,subst_comb]

def identify (R : Type) [CommRing R] (hn : 1 ≤ n) :
    ideal (element R n) ≃ₗ[R] piece R n :=
  (LinearEquiv.ofInjective (wordMap R n) (word_injective R n)).trans
    ((LinearEquiv.ofEq _ _ (image R hn)).trans
      (freeEquiv R (single_positive _) (single_bounded _ (full n).card) le_rfl).symm)

theorem identify_read (hn : 1 ≤ n) (x : ideal (element R n)) :
    readFree R _ (identify R hn x).val = wordMap R n x := by
  let e := freeEquiv R (α := full n) (single_positive _)
    (single_bounded _ (full n).card) le_rfl
  let y := LinearEquiv.ofEq _ _ (image R hn)
    (LinearEquiv.ofInjective (wordMap R n) (word_injective R n) x)
  exact congrArg Subtype.val (e.apply_symm_apply y)

end Multilinear

end LieVertices

end
end CommutingLifts
