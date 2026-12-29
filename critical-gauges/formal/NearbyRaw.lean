import NearbyBasis

/-! Normalization on the full product of the two linear and
translation spaces. No restriction on coordinate directions or
on the location of the first fixed point. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

abbrev Raw := Projection.System × (Bool → Point)
def original : Raw := (matrices,Projection.offset)
def frame (r : Raw) := basis (r.1 false)
def fixed (r : Raw) := (unitMap - r.1 false).inverse (r.2 false)
def normalized (r : Raw) : Params :=
  (roots (r.1 false), ((frame r).inverse.comp (r.1 true)).comp (frame r),
    (frame r).inverse (r.1 true (fixed r) + r.2 true - fixed r))
def restore (r : Raw) := affineMap (frame r) (fixed r)

theorem fixed_base : fixed original = 0 := by
  have e : Projection.offset false = 0 := by
    change left 0 = 0
    exact left_zero
  simp [fixed,original,e]

theorem frame_base : frame original = unitMap := basis_center

theorem normalized_base : normalized original = base := by
  unfold normalized
  rw [frame_base,fixed_base,show original.1 false = centerA from rfl,roots_center,
    map_zero,zero_add,sub_zero]
  simp only [unitMap,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]
  rfl

theorem first_cont : Continuous (fun r : Raw => r.1 false) := by fun_prop

theorem frame_cont : ContinuousAt frame original :=
  basis_cont.comp (f := fun r : Raw => r.1 false) (x := original) first_cont.continuousAt

theorem fixed_cont : ContinuousAt fixed original := by
  have c : Continuous (fun r : Raw => unitMap - r.1 false) := continuous_const.sub first_cont
  exact ((inverse_cont fixed_point_regular).comp (f := fun r : Raw => unitMap - r.1 false) (x := original) c.continuousAt).clm_apply
    (by fun_prop : ContinuousAt (fun r : Raw => r.2 false) original)

theorem normalized_cont : ContinuousAt normalized original := by
  have b : ContinuousAt (fun r : Raw => r.1 true) original := by fun_prop
  have t : ContinuousAt (fun r : Raw => r.2 true) original := by fun_prop
  have u : ContinuousAt (fun r : Raw => (frame r).inverse) original :=
    (inverse_cont basis_regular).comp (f := frame) (x := original) frame_cont
  exact (roots_cont.comp (f := fun r : Raw => r.1 false) (x := original) first_cont.continuousAt).prodMk_nhds
    (((u.clm_comp b).clm_comp frame_cont).prodMk_nhds
      (u.clm_apply (((b.clm_apply fixed_cont).add t).sub fixed_cont)))

structure Admissible (P : Set Params) (r : Raw) : Prop where
  inside : normalized r ∈ P
  regular : (frame r).IsInvertible
  linear : ∀ i x, r.1 i (frame r x) = frame r (system (normalized r) i x)
  affine : ∀ i, r.1 i (fixed r) + r.2 i = frame r (shift (normalized r) i) + fixed r

theorem admissible {P : Set Params} (hp : P ∈ 𝓝 base) :
    ∀ᶠ r in 𝓝 original, Admissible P r := by
  have x : ∀ᶠ r in 𝓝 original, normalized r ∈ P :=
    normalized_cont (by rwa [normalized_base])
  have y : ∀ᶠ r in 𝓝 original, (frame r).IsInvertible :=
    frame_cont.eventually (invertible_near basis_regular)
  have v : ∀ᶠ r in 𝓝 original, (unitMap-r.1 false).IsInvertible :=
    (continuous_const.sub first_cont).continuousAt.eventually (invertible_near fixed_point_regular)
  have u : ∀ᶠ r in 𝓝 original, ∀ t : Point,
      r.1 false (frame r t) = frame r (diagonal (roots (r.1 false)) t) :=
    (first_cont.continuousAt (x := original)).eventually
      (p := fun A => ∀ t : Point, A (basis A t) = basis A (diagonal (roots A) t)) diagonalized
  filter_upwards [x,y,v,u] with r a b c e
  refine ⟨a,b,?_,?_⟩
  · intro i t
    cases i
    · exact e t
    change r.1 true (frame r t) = frame r ((frame r).inverse (r.1 true (frame r t)))
    rw [b.self_apply_inverse]
  intro i
  cases i
  · have d : fixed r - r.1 false (fixed r) = r.2 false := c.self_apply_inverse (r.2 false)
    rw [shift,map_zero,zero_add,← d,add_sub_cancel]
  change r.1 true (fixed r) + r.2 true =
    frame r ((frame r).inverse (r.1 true (fixed r) + r.2 true - fixed r)) + fixed r
  rw [b.self_apply_inverse,sub_add_cancel]

end Critical.Cantor.Near
end
