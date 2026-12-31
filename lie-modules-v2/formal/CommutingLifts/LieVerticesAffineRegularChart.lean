module

public import CommutingLifts.LieVerticesAffineRegularNatural
public import CommutingLifts.LieVerticesRelativeDual

/-!
# Homogeneous coordinates for the two pivots
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

/-- Retain the ambient lattice when passing to the next pair of intervals. -/
structure Chart (K W V : Type) [Field K] [AddCommGroup W] [AddCommGroup V]
    [Module K W] [Module K V] where
  q : W →ₗ[K] K × V
  onto : Function.Surjective q

namespace Chart

variable (s : Chart K W V)

abbrev time := (LinearMap.fst K K V).comp s.q
abbrev space := (LinearMap.snd K K V).comp s.q

abbrev E := toDual (LinearMap.ker s.q)
abbrev H := toDual (LinearMap.ker s.space)
abbrev Y := toDual (LinearMap.ker s.time)

theorem find (t : K) (v : V) : ∃ w, s.time w = t ∧ s.space w = v := by
  obtain ⟨w,hw⟩ := s.onto (t,v)
  exact ⟨w,congrArg Prod.fst hw,congrArg Prod.snd hw⟩

theorem space_onto : Function.Surjective s.space := fun v =>
  (s.find 0 v).imp fun _ hw => hw.2

theorem time_onto : Function.Surjective s.time := fun t =>
  (s.find t 0).imp fun _ hw => hw.1

variable (e : V ≃ₗ[K] K × U)

def child : Chart K W U where
  q := e.toLinearMap.comp s.space
  onto := e.surjective.comp s.space_onto

abbrev hyperplane := toDual (LinearMap.ker (s.time - (s.child e).time))

theorem mem_plane (x : W) :
    x ∈ ofDual (s.hyperplane e) ↔ s.time x = (e (s.space x)).1 :=
  LinearMap.mem_ker.trans sub_eq_zero

theorem mem_axis (x : W) :
    x ∈ ofDual (s.child e).H ↔ (e (s.space x)).2 = 0 :=
  LinearMap.mem_ker

theorem child_E : (s.child e).E = s.H := by
  apply congrArg toDual
  ext x
  change e (s.space x) = 0 ↔ s.space x = 0
  exact map_eq_zero_iff _ e.injective

theorem child_Y : (s.child e).Y = next s.H s.Y (s.hyperplane e) := by
  change toDual (LinearMap.ker (s.child e).time) =
    toDual ((ofDual (s.hyperplane e) ⊓ LinearMap.ker s.time) ⊔ LinearMap.ker s.space)
  apply congrArg toDual
  ext x
  change (e (s.space x)).1 = 0 ↔ _
  constructor
  · intro hx
    obtain ⟨a,ha,hs⟩ := s.find (s.time x) 0
    refine Submodule.mem_sup.mpr ⟨x - a,⟨(s.mem_plane e _).mpr ?_,LinearMap.mem_ker.mpr ?_⟩,
      a,LinearMap.mem_ker.mpr hs,sub_add_cancel _ _⟩
    · rw [map_sub,ha,sub_self,map_sub,hs,sub_zero,hx]
    · rw [map_sub,ha,sub_self]
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    have ht := (s.mem_plane e a).mp ha.1
    rw [map_add,LinearMap.mem_ker.mp hb,add_zero,← ht,LinearMap.mem_ker.mp ha.2]

variable [FiniteDimensional K W] [FiniteDimensional K V] [FiniteDimensional K U]

omit [FiniteDimensional K V] in
theorem dim_kernel (f : W →ₗ[K] V) (hf : Function.Surjective f) :
    dim (toDual (LinearMap.ker f)) = finrank K V := by
  have hm := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at hm
  have := dim_add (LinearMap.ker f)
  omega

omit [FiniteDimensional K V] in
theorem height : dim s.H = finrank K V := dim_kernel s.space s.space_onto

theorem cut : Cut s.E s.H := by
  constructor
  · change LinearMap.ker s.q ≤ LinearMap.ker s.space
    exact LinearMap.ker_le_ker_comp _ _
  · rw [s.height,show dim s.E = _ from dim_kernel s.q s.onto,Module.finrank_prod,
      Module.finrank_self,add_comm]

omit [FiniteDimensional K V] in
theorem point : Point s.E s.H s.Y := by
  have ht : LinearMap.ker s.q ≤ LinearMap.ker s.time := LinearMap.ker_le_ker_comp _ _
  refine ⟨⟨ht,?_⟩,(dim_kernel s.time s.time_onto).trans (Module.finrank_self _)⟩
  obtain ⟨x,hx,hy⟩ := s.find 1 0
  intro hn
  exact one_ne_zero (hx.symm.trans (LinearMap.mem_ker.mp (hn (LinearMap.mem_ker.mpr hy))))

omit [FiniteDimensional K V] [FiniteDimensional K U] in
theorem plane_point : Point s.E s.H (s.hyperplane e) := by
  have ht : LinearMap.ker s.q ≤ LinearMap.ker (s.time - (s.child e).time) := by
    intro x hx
    apply (s.mem_plane e _).mpr
    change (s.q x).1 = (e (s.q x).2).1
    rw [LinearMap.mem_ker.mp hx]
    simp
  have ho : Function.Surjective (s.time - (s.child e).time) := by
    intro a
    obtain ⟨x,hx,hy⟩ := s.find a 0
    refine ⟨x,?_⟩
    change s.time x - (e (s.space x)).1 = a
    rw [hx,hy,map_zero]
    simp
  refine ⟨⟨ht,?_⟩,(dim_kernel _ ho).trans (Module.finrank_self _)⟩
  obtain ⟨x,hx,hy⟩ := s.find 1 0
  intro hn
  have he := (s.mem_plane e x).mp (hn (LinearMap.mem_ker.mpr hy))
  rw [hx,hy,map_zero] at he
  exact one_ne_zero he

omit [FiniteDimensional K W] [FiniteDimensional K V] [FiniteDimensional K U] in
theorem plane_ne : s.hyperplane e ≠ s.Y := by
  intro he
  obtain ⟨x,hx,hy⟩ := s.find 0 (e.symm (1,0))
  have hm : x ∈ ofDual (s.hyperplane e) := he.symm ▸ LinearMap.mem_ker.mpr hx
  have ht := (s.mem_plane e x).mp hm
  rw [hx,hy,e.apply_symm_apply] at ht
  exact zero_ne_one ht

def pair : Pair s.E s.H s.Y :=
  ⟨⟨s.hyperplane e,s.plane_point e,s.plane_ne e⟩,(s.child e).H,
    by rw [← s.child_E e]; exact (s.child e).cut,
    by change ¬next s.H s.Y (s.hyperplane e) ≤ _; rw [← s.child_Y e]; exact (s.child e).point.1.2⟩

end Chart

end
end CommutingLifts.LieVertices.AffineRegular
