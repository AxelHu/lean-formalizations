module

public import CommutingLifts.LieVerticesHigherCharacter

/-!
# All cohomology groups of a nontrivial cyclic character line
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R B : Type} [CommRing R] [IsDomain R] [Group B] [Fintype B]

namespace Character

variable (χ : B →* Rˣ) (s : B)

open Cyclic

variable (hs : Generates s) (hn : χ s ≠ 1)

def evenIso (n : ℕ) (h : n % 2 = 0) :
    GroupH (line χ) n ≃ₗ[R] (Empty → R) := by
  let C := model R s hs
  refine (C.comparison (resolves s hs R) n (line χ)).symm.trans
    (?_ : C.H (line χ) n ≃ₗ[R] (Empty → R))
  apply (C.window (line χ) n).compare 0
  · intro x
    exact ⟨0,funext fun i => nomatch i⟩
  intro x
  have hd : period (extended (line χ)) s (odd n) (x.val ()) = 0 := congrFun x.property ()
  rw [show odd n = false by simp [odd,h],difference_q,neg_eq_zero] at hd
  have hz : x.val () = 0 := (mul_eq_zero.mp hd).resolve_left (nonzero χ s hn)
  refine ⟨fun _ => ⟨0,(map_zero _).trans ?_⟩,fun _ => rfl⟩
  exact funext fun () => hz.symm

def oddIso (n : ℕ) (h : n % 2 = 0) :
    GroupH (line χ) (n+1) ≃ₗ[R] Reduction (q χ s) R := by
  let C := model R s hs
  refine (C.comparison (resolves s hs R) (n+1) (line χ)).symm.trans
    (?_ : C.H (line χ) (n+1) ≃ₗ[R] Reduction (q χ s) R)
  let W := C.window (line χ) (n+1)
  let f : W.cycles →ₗ[R] R :=
    { toFun := fun x => x.val ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hm : odd n = false := by simp [odd,h]
  refine W.compare ((quotientMap (q χ s)).comp f) ?_ ?_
  · intro y
    obtain ⟨v,rfl⟩ := quotient_onto (q χ s) y
    refine ⟨⟨fun _ => v,?_⟩,rfl⟩
    funext i
    cases i
    change period (extended (line χ)) s (odd (n+1)) v = 0
    rw [odd_succ,hm,Bool.not_false,norm_zero χ s hn]
  intro x
  refine (Cohomology.Adjacent.red_zero (q χ s) (box R R) (x.val ())).trans ?_
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun _ => -v,?_⟩
    funext i
    cases i
    change period (extended (line χ)) s (odd n) (-v) = x.val ()
    rw [hm,difference_q,mul_neg,neg_neg]
    exact hv
  rintro ⟨z,hz⟩
  have he : period (extended (line χ)) s (odd n) (z ()) = x.val () := congrFun hz ()
  rw [hm,difference_q] at he
  exact ⟨-z (),by rw [smul_eq_mul,mul_neg]; exact he⟩

end Character

end
end CommutingLifts.LieVertices.Higher
