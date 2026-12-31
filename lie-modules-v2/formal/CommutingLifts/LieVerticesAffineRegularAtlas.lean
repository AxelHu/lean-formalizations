module

public import CommutingLifts.LieVerticesAffineRegularAnchor

/-!
# Coordinates for every pair and its full stabilizer
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

/-- Pair equality can be tested on the two underlying vertices. -/
theorem pair_eq {P : Type} [Lattice P] [OrderBot P] [Geometry P] {E H Y : P}
    {i j : Pair E H Y} (hr : i.1.val = j.1.val) (hc : i.2.val = j.2.val) : i = j := by
  obtain ⟨r,c⟩ := i
  obtain ⟨s,d⟩ := j
  have ht : r = s := Subtype.ext hr
  subst s
  exact congrArg (Sigma.mk r) (Subtype.ext hc)

namespace Chart

variable [FiniteDimensional K W] [FiniteDimensional K V] [FiniteDimensional K U]
    (s : Chart K W V)

theorem pair_surjective (e₀ : V ≃ₗ[K] K × U) :
    Function.Surjective (fun e : V ≃ₗ[K] K × U => s.pair e) := by
  rintro ⟨r,c⟩
  obtain ⟨a,hr,hc,ht,hu⟩ := s.anchor r c
  have hs (v : V) : ∃ t : K, v - t • s.space a ∈ s.direction r := by
    obtain ⟨x,hx,hv⟩ := s.lift_space r v
    exact ⟨s.time x,hv ▸ s.remainders r hr ht hx⟩
  obtain ⟨f,hf,hf'⟩ := split_equiv (s.direction r) _ hu hs
  have hd : finrank K (s.direction r) = finrank K U := by
    have h := f.finrank_eq.symm.trans e₀.finrank_eq
    rw [Module.finrank_prod,Module.finrank_prod] at h
    omega
  let u := LinearEquiv.ofFinrankEq _ _ hd
  let e := f.trans ((LinearEquiv.refl K K).prodCongr u)
  have hx : s.hyperplane e = r.val := by
    have hl : ofDual r.val ≤ ofDual (s.hyperplane e) := by
      intro x hm
      exact (s.mem_plane e x).mpr (hf _ _ (s.remainders r hr ht hm)).symm
    exact dim_eq hl (by rw [r.property.1.2,(s.plane_point e).2])
  have hd' : (s.child e).H = c.val := by
    have hl : ofDual (s.child e).H ≤ ofDual c.val := by
      intro x hm
      have hy : (f (s.space x)).2 = 0 := u.injective
        (((s.mem_axis e x).mp hm).trans (map_zero u).symm)
      have he : LinearMap.ker s.space ≤ ofDual c.val := c.property.1.le
      have ha : x - (f (s.space x)).1 • a ∈ LinearMap.ker s.space :=
        LinearMap.mem_ker.mpr (by rw [map_sub,map_smul,← hf' _ hy,sub_self])
      exact (sub_add_cancel x ((f (s.space x)).1 • a)) ▸ (ofDual c.val).add_mem (he ha) ((ofDual c.val).smul_mem _ hc)
    apply Eq.symm
    apply dim_eq (show c.val ≤ (s.child e).H from hl)
    have h := (s.child e).cut.gap
    rw [s.child_E] at h
    have := c.property.1.gap
    omega
  exact ⟨e,pair_eq hx hd'⟩

omit [FiniteDimensional K V] in
theorem pair_coordinates (e f : V ≃ₗ[K] K × U) (h : s.pair e = s.pair f) (v : V) :
    (e v).1 = (f v).1 ∧ ((e v).2 = 0 ↔ (f v).2 = 0) := by
  obtain ⟨x,hx,hy⟩ := s.find (e v).1 v
  have hm : x ∈ ofDual (s.hyperplane e) := (s.mem_plane e _).mpr (by rw [hy,hx])
  have he : s.hyperplane e = s.hyperplane f := congrArg (fun i => i.1.val) h
  have hc : (s.child e).H = (s.child f).H := congrArg (fun i => i.2.val) h
  rw [he,s.mem_plane,hx,hy] at hm
  refine ⟨hm,?_⟩
  rw [← hy,← s.mem_axis,← s.mem_axis,hc]

end Chart

abbrev diag (d : U ≃ₗ[K] U) : (K × U) ≃ₗ[K] K × U :=
  (LinearEquiv.refl K K).prodCongr d

/-- An automorphism preserving both first coordinates and the distinguished
line has no shear. -/
theorem diagonal (g : (K × U) ≃ₗ[K] K × U)
    (ht : ∀ x, (g x).1 = x.1)
    (hz : ∀ x, (g x).2 = 0 ↔ x.2 = 0) :
    ∃ d : U ≃ₗ[K] U, g = diag d := by
  let f : U →ₗ[K] U :=
    (LinearMap.snd K K U).comp (g.toLinearMap.comp (LinearMap.inr K K U))
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).mpr
    fun u hu => (hz (0,u)).mp hu
  have ho : Function.Surjective f := by
    intro v
    obtain ⟨⟨a,u⟩,he⟩ := g.surjective (0,v)
    have ha := (ht (a,u)).symm.trans (congrArg Prod.fst he)
    change a = 0 at ha
    subst a
    exact ⟨u,congrArg Prod.snd he⟩
  refine ⟨LinearEquiv.ofBijective f ⟨hi,ho⟩,LinearEquiv.ext fun x => Prod.ext (ht x) ?_⟩
  change (g x).2 = (g (0,x.2)).2
  have he : (x.1,0) + (0,x.2) = x := Prod.ext (add_zero _) (zero_add _)
  rw [← congrArg g he,map_add,Prod.snd_add,(hz _).mpr rfl,zero_add]

end
end CommutingLifts.LieVertices.AffineRegular
