module
public import CommutingLifts.LieVerticesLiftActions
public import CommutingLifts.LieVerticesLiftArbitrary
public import CommutingLifts.LieVerticesLocalSplitResidueField

/-!
# Permutation complexes over the local ring and both representations on their homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix MulAction Cancellation OrbitRank FlagAction
namespace HomotopyLift

variable {R X G : Type} [CommRing R] [Group G] [Fintype X] [DecidableEq X] [MulAction G X]

structure Cell (G R X : Type) [CommRing R] [Group G] [Fintype X] [DecidableEq X]
    [MulAction G X] where
  w : X → ℤ
  d : Matrix X X R
  homogeneous : ∀ g : G, ∀ i, w (g • i) = w i
  stable : ∀ g : G, ∀ i j, d (g • i) (g • j) = d i j
  step : Degree w (-1) d
  square : d*d = 0

namespace Cell

variable (a : Cell G R X)

abbrev rep := action a.stable

def system (S : Type) [Field S] [Algebra R S] : Box.System G S X where
  w := a.w
  d := over S a.d
  hw := a.homogeneous
  hd := over_stable a.stable S
  step := mapped_step (algebraMap R S) a.step
  square := by
    change (algebraMap R S).mapMatrix a.d * (algebraMap R S).mapMatrix a.d = 0
    rw [← map_mul,a.square,map_zero]

theorem realize {S : Type} [Field S] (b : Box.System G S X) :
    Affords b (action b.hd) := by
  refine ⟨LinearEquiv.refl S (H b.d),?_⟩
  intro g y
  obtain ⟨v,rfl⟩ := (boundaries b.d).mkQ_surjective y
  exact Move.rho_eq (toPermHom G X) b.hd b.square g (q b.d v)

theorem identification (S : Type) [Field S] [Algebra R S] :
    Affords (a.system S) (action (over_stable a.stable S)) :=
  realize (a.system S)

variable {K : Type} [Field K] [Algebra R K] [IsLocalHom (algebraMap R K)]
    (hf : Function.Surjective (algebraMap R K))
    {n : ℤ} (hc : Concentrated a.w (over K a.d) n)

include hf hc

theorem contraction : ∃ r, Contraction a.w a.d n r ∧ IsIdempotentElem r :=
  split (algebraMap R K) hf a.step a.square hc

theorem regular [IsLocalRing R] : Free R (H a.d) ∧ Module.Finite R (H a.d) := by
  obtain ⟨_,c,_⟩ := a.contraction hf hc
  exact ⟨c.free,c.finite⟩

theorem arbitrary (S : Type) [CommRing S] [Algebra R S] :
    IsBaseChange S (onH S a.d) := by
  obtain ⟨_,c,_⟩ := a.contraction hf hc
  exact Contraction.base S c

theorem concentrated (S : Type) [Field S] [Algebra R S] :
    Concentrated (a.system S).w (a.system S).d n :=
  all_fields (algebraMap R K) hf a.step a.square hc (algebraMap R S)

end Cell
end HomotopyLift

end LieVertices

end
end CommutingLifts
