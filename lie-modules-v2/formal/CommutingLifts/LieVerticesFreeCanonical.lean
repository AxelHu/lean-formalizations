module
public import CommutingLifts.LieVerticesFreeAnchoredBase

/-!
# Independence of the initial letter and equivariance after base change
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

namespace Anchored

variable {A : Type} {s : List A} {a : A}
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

variable [Finite A]

theorem rank (R : Type) [CommRing R] [Nontrivial R] (ha : a ∈ s) (hd : s.Nodup) :
    finrank R (space R s) = (s.length - 1).factorial := by
  let := Fintype.ofEquiv _ (reorder ha).symm
  rw [finrank_eq_card_basis (basis R ha hd),← Nat.card_eq_fintype_card,card ha hd]

variable (S : Type) [CommRing S] [Algebra R S]

theorem independent_initial {b : A} (ha : a ∈ s) (hb : b ∈ s) (hd : s.Nodup) :
    extension (R := R) S ha hd = extension S hb hd := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with

  | tmul r x =>
    have hi : Function.Injective (read S s) := (readFree_injective S A).comp Subtype.val_injective
    apply hi
    rw [LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap,pure,pure]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

end Anchored
open Anchored
open scoped TensorProduct

theorem rank (R : Type) [CommRing R] [Nontrivial R] (hn : 1 ≤ n) :
    finrank R (piece R n) = (n-1).factorial := by
  let i : Letter n := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  exact (Anchored.rank R (complete i) (distinct n)).trans
    (congrArg (fun k => (k-1).factorial) (length_initial le_rfl))

theorem read_action (hn : 1 ≤ n) (g : Sn n) (x : piece R n) :
    Anchored.read R (standard n) (action R hn g x) =
      Word.subst g (Anchored.read R (standard n) x) :=
  read_letters g x.val

theorem map_rename (φ : R →+* S) (g : Sn n) (v : W R (Letter n)) :
    mapRingHom _ φ (Word.subst g v) = Word.subst g (mapRingHom _ φ v) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom φ (FreeMonoid.map g)) v

variable (S : Type) [CommRing S] [Algebra R S]

def base (hn : 1 ≤ n) :
    S ⊗[R] piece R n ≃ₗ[S] piece S n :=
  extension S (complete (⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩ : Letter n)) (distinct n)

theorem base_read (hn : 1 ≤ n) (r : S) (x : piece R n) :
    Anchored.read S (standard n) (base S hn (r ⊗ₜ[R] x)) =
      r • mapRingHom _ (algebraMap R S) (Anchored.read R (standard n) x) :=
  pure S _ _ r x

theorem base_action (hn : 1 ≤ n) (g : Sn n) (x : S ⊗[R] piece R n) :
    base S hn ((action R hn g).baseChange S x) = action S hn g (base S hn x) := by
  induction x using TensorProduct.inductionOn with

  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul r y =>
    have hi : Function.Injective (Anchored.read S (standard n)) :=
      (readFree_injective S _).comp Subtype.val_injective
    apply hi
    rw [LinearMap.baseChange_tmul,base_read,read_action,read_action,base_read,
      map_rename,map_smul]

end Multilinear

end LieVertices

end
end CommutingLifts
