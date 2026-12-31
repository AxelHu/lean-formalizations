module
public import CommutingLifts.LieVerticesLiftContraction

/-!
# Concentration in the residue field gives a universal split complex over a local ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix
namespace HomotopyLift

variable {R X : Type} [CommRing R] {w : X → ℤ} {n j k : ℤ}

local notation "M" => Matrix X X R


open Cancellation

variable [Fintype X] [DecidableEq X] {d : Matrix X X R}
    {K : Type} [Field K] (f : R →+* K)

theorem lifts {x : Matrix X X K} (hf : Function.Surjective f) :
    ∃ y : M, f.mapMatrix y = x ∧ ∀ i l, x i l = 0 → y i l = 0 := by
  choose r hr using hf
  refine ⟨Matrix.of fun i l => if x i l = 0 then 0 else r (x i l),?_,?_⟩
  · ext i l
    change f (if x i l = 0 then 0 else r (x i l)) = x i l
    split
    · next h => rw [map_zero,h]
    · exact hr _
  · intro i l h
    rw [of_apply,ite_eq_left h]

theorem mapped_step (hd : Degree w (-1) d) : Step w (f.mapMatrix d) := by
  intro i l h
  change f (d i l) = 0
  rw [hd i l (by omega),map_zero]

theorem prepare {b : Matrix X X K} (hd : Step w b) (sq : b*b = 0)
    (hc : Concentrated w b n) :
    ∃ t r, Degree w 1 t ∧ Degree w 0 r ∧ Rows w n r ∧ unitTest b t r = 1 := by
  obtain ⟨a⟩ := Box.lifts hd sq
  have ht : Degree w 1 a.h := a.rises
  have he : Degree w 0 a.q := fun i j h => a.q_same hd i j (by omega)
  refine ⟨a.h + a.h*a.q,a.r,ht.add (ht.mul he),?_,?_,?_⟩
  · exact fun i j h => a.r_same hd i j (by omega)
  · intro i j h
    by_contra e
    exact h ((a.pin hd sq hc).layer i j e).1
  · rw [unitTest,add_comm _ a.r]
    exact a.homotopy sq

/-- The test requires only reflection of units and a lift of the entries.
    There is no Henselian or characteristic-zero assumption. -/
theorem split [IsLocalHom f] (hf : Function.Surjective f)
    (hd : Degree w (-1) d) (sq : d*d = 0) (hc : Concentrated w (f.mapMatrix d) n) :
    ∃ r, Contraction w d n r ∧ IsIdempotentElem r := by
  have hs : f.mapMatrix d * f.mapMatrix d = 0 := by rw [← map_mul,sq,map_zero]
  obtain ⟨t,r,ht,hr,he,hu⟩ := prepare (mapped_step f hd) hs hc
  obtain ⟨h,eh,hz⟩ := lifts (x := t) f hf
  obtain ⟨e,ee,ez⟩ := lifts (x := r) f hf
  have a : Degree w 1 h := fun i l n => hz i l (ht i l n)
  have b : Degree w 0 e := fun i l n => ez i l (hr i l n)
  have c : Rows w n e := fun i l n => ez i l (he i l n)
  have hv : IsUnit (unitTest d h e) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_of_map_unit f
    rw [RingHom.map_det,unitTest,map_add,map_add,map_mul,map_mul,eh,ee,
      show f.mapMatrix d * t + t * f.mapMatrix d + r = 1 from hu,det_one]
    exact isUnit_one
  obtain ⟨q,hq⟩ := retract hd a b c sq hv
  exact ⟨_,hq.normal sq⟩

theorem all_fields [IsLocalHom f] (hf : Function.Surjective f)
    (hd : Degree w (-1) d) (sq : d*d = 0) (hc : Concentrated w (f.mapMatrix d) n)
    {L : Type} [Field L] (g : R →+* L) : Concentrated w (g.mapMatrix d) n := by
  obtain ⟨_,h,_⟩ := split f hf hd sq hc
  exact (h.change g).field.concentrated

end HomotopyLift

end LieVertices

end
end CommutingLifts
