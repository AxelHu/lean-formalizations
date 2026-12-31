module
public import CommutingLifts.LieVerticesEliminated

/-!
# The critical coordinates as a basis of the actual homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction

namespace Morse

variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]

local notation "V" => X → K
local notation "M" => Matrix X X K

namespace Matching
variable {d : Matrix X X K} {w : X → ℤ} {n : ℤ} (a : Matching w d n)

local notation "U" => {i : X // a.up i}

variable (step : Step w d) (sq : d*d = 0)
local notation "C" => {i : X // a.Critical i}

include step sq in
theorem coord_onto : Function.Surjective a.coord := by
  intro v
  let x := fun i => if h : a.Critical i then v ⟨i,h⟩ else 0
  obtain ⟨u,hu,h⟩ := a.solve (lin d x)
  have hf : a.Free (x - u) := by
    intro j
    have hj : ¬ a.Critical (a.low j) := fun hj => hj.2 j rfl
    change x _ - u _ = 0
    rw [a.free_of_supported hu j,show x (a.low j) = 0 from dite_eq_right hj,sub_zero]
  have hd : a.Free (lin d (x-u)) := by rw [map_sub]; exact h
  refine ⟨⟨x-u,a.closed step sq hf hd,funext hf⟩,?_⟩
  ext i
  change x i.val - u i.val = _
  rw [hu i.val i.property.1,sub_zero]
  exact dite_eq_left i.property

def toClass : a.representatives →ₗ[K] Homology (lin d) :=
  (boundaries (lin d)).mkQ.comp (Submodule.inclusion inf_le_left)

include sq in
theorem class_onto : Function.Surjective a.toClass := by
  intro y
  obtain ⟨v,rfl⟩ := (boundaries (lin d)).mkQ_surjective y
  obtain ⟨z,hf,hz,he⟩ := a.clear_cycle sq (x := v.val) v.property
  refine ⟨⟨z,hz,funext hf⟩,?_⟩
  change (boundaries (lin d)).mkQ ⟨z,hz⟩ = _
  rw [eq_comm,← sub_eq_zero,← map_sub,Retraction.kernel_mk]
  exact he

include step sq in
theorem class_injective : Function.Injective a.toClass := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  exact Subtype.ext (a.no_boundary step sq (fun i => congrFun x.property.2 i)
    ((Retraction.kernel_mk ⟨x.val,x.property.1⟩).mp hx))

def coords (step : Step w d) (sq : d*d = 0) :
    Homology (lin d) ≃ₗ[K] (C → K) :=
  (LinearEquiv.ofBijective a.toClass
    ⟨a.class_injective step sq,a.class_onto sq⟩).symm.trans
    (LinearEquiv.ofBijective a.coord ⟨a.coord_injective,a.coord_onto step sq⟩)

theorem coords_apply (x : LinearMap.ker (lin d)) (hf : a.Free x.val) (i : C) :
    a.coords step sq ((boundaries (lin d)).mkQ x) i = x.val i.val := by
  let z : a.representatives := ⟨x.val,x.property,funext hf⟩
  let b := LinearEquiv.ofBijective a.toClass
    ⟨a.class_injective step sq,a.class_onto sq⟩
  change a.coord (b.symm (b z)) _ = _
  rw [b.symm_apply_apply]
  rfl

end Matching
end Morse

end LieVertices

end
end CommutingLifts
