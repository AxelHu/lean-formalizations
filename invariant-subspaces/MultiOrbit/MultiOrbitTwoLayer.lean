module
public import MultiOrbit.MultiOrbitQuotientQuantitative

@[expose] public section

open Module
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V I X : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Restriction to an actually invariant submodule. -/
def restrictionEquiv (K0 : Submodule K V) (e : V≃ₗ[K]V)
    (hK : K0.map e.toLinearMap=K0) : K0≃ₗ[K]K0 :=
  e.ofSubmodules K0 K0 hK

omit [FiniteDimensional K V] in
theorem restriction_comm (K0 : Submodule K V) (e : V≃ₗ[K]V)
    (hK : K0.map e.toLinearMap=K0) :
    K0.subtype.comp (restrictionEquiv K0 e hK).toLinearMap=e.toLinearMap.comp K0.subtype := rfl

/-- An explicit sufficient numerical condition for a reducible two-layer
representation. Both factors are actual irreducible representations;
the shared-word estimate controls the genuine kernel family with k′,
and its one-sided bound then pays for the quotient rank. No assumption of
split subspaces, independent group action, or adding per-factor maxima. -/
theorem two_layer_quadratic
    (B : X→Submodule K V) (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (K0 : Submodule K V)
    (hK : ∀ i,K0.map (T i).toLinearMap=K0)
    (hIQ : irreducible (fun i=>(quotientEquiv K0 (T i) (hK i)).toLinearMap))
    (hIK : irreducible (fun i=>(restrictionEquiv K0 (T i) (hK i)).toLinearMap))
    (k k' : ℕ) (hk' : k'≤k) (hd : ∀ x y,dist (B x) (B y)≤k)
    (x0 : X) (r s : ℕ) (hr : 0<r)
    (hr0 : finrank K ((B x0).map K0.mkQ).dualAnnihilator=r)
    (hrmax : ∀ x,finrank K ((B x).map K0.mkQ).dualAnnihilator≤r)
    (hsmin : ∀ x,s≤finrank K ((B x).map K0.mkQ).dualAnnihilator)
    (hD : 1<finrank K (V⧸K0))
    (hbudget : let D:=finrank K (V⧸K0)
      2*k*D<D*(k'+1)+(D-r)*(r+s))
    (hremain : finrank K (V⧸K0)-s+k'^2≤k^2) :
    ∃ H : Submodule K V,H≤K0 ∧ (∀ i,H.map (T i).toLinearMap=H) ∧
      ∀ x,dist H (B x)≤k ∧ dist (B x) H≤k^2 := by
  classical
  let C (x : X):=(B x).comap K0.subtype
  let F (i : I):=restrictionEquiv K0 (T i) (hK i)
  have hCmap (x : X) : (C x).map K0.subtype=B x⊓K0 := by
    unfold C
    rw [Submodule.map_comap_eq,Submodule.range_subtype,inf_comm]
  have hmC (i : I) (x : X) : (C x).map (F i).toLinearMap=C (π i x) := by
    have hh : ((C x).map (F i).toLinearMap).map K0.subtype=(C (π i x)).map K0.subtype := by
      rw [←Submodule.map_comp,restriction_comm,Submodule.map_comp,hCmap,hCmap]
      have he : (B x⊓K0).map (T i).toLinearMap=(B x).map (T i).toLinearMap⊓K0.map (T i).toLinearMap := by
        rw [Submodule.map_inf_eq_map_inf_comap,Submodule.comap_map_eq_of_injective (T i).injective]
      rw [he,hm,hK]
    have he:=congrArg (Submodule.comap K0.subtype) hh
    rwa [Submodule.comap_map_eq_of_injective Subtype.val_injective,
      Submodule.comap_map_eq_of_injective Subtype.val_injective] at he
  have hCD (x y : X) : dist (C x) (C y)=relDist (B x⊓K0) (B y⊓K0) := by
    have hh:=relDist_map K0.subtype (C x) (C y)
      (by rw [LinearMap.ker_eq_bot.mpr Subtype.val_injective]; exact bot_le)
    rw [hCmap,hCmap,relDist_eq_dist (C x) (C y)] at hh
    exact hh.symm
  have hf (x y : X) : relFinite (B x) (B y) := by unfold relFinite; infer_instance
  have hd' (x y : X) : relDist (B x) (B y)≤k := by rw [relDist_eq_dist]; exact hd _ _
  have hdist (x y : X) : dist (C x) (C y)≤k' := by
    have hh := quotient_kernel_uniform_budget B T π hm K0 hK hIQ k hf hd' x0 r s hr hr0 hrmax hsmin hD x y
    dsimp only at hh hbudget
    rw [←hCD] at hh
    by_contra! hn
    have hm := Nat.mul_le_mul_left (finrank K (V⧸K0)) (show k'+1≤dist (C x) (C y) by omega)
    omega
  obtain ⟨H',_,hInv,hbound⟩:=irreducible_multi_orbit_quadratic C F π hmC hIK k' hdist
  let H:=H'.map K0.subtype
  have hHK : H≤K0 := by
    rintro _ ⟨v,hv,rfl⟩
    exact v.property
  have hInv' (i : I) : H.map (T i).toLinearMap=H := by
    unfold H
    rw [←Submodule.map_comp,←restriction_comm K0 (T i) (hK i),Submodule.map_comp,hInv i]
  refine ⟨H,hHK,hInv',fun x=>?_⟩
  have h1 : relDist H (B x⊓K0)=dist H' (C x) := by
    have hh:=relDist_map K0.subtype H' (C x)
      (by rw [LinearMap.ker_eq_bot.mpr Subtype.val_injective]; exact bot_le)
    rw [hCmap,relDist_eq_dist H' (C x)] at hh
    exact hh
  have h2 : relDist (B x⊓K0) H=dist (C x) H' := by
    have hh:=relDist_map K0.subtype (C x) H'
      (by rw [LinearMap.ker_eq_bot.mpr Subtype.val_injective]; exact bot_le)
    rw [hCmap,relDist_eq_dist (C x) H'] at hh
    exact hh
  have h1' : relDist H (B x)=relDist H (B x⊓K0) := by
    rw [←relDist_inf_base H (B x),←relDist_inf_base H (B x⊓K0)]
    have he : H⊓(B x⊓K0)=H⊓B x := by
      rw [←inf_assoc,inf_comm H (B x),inf_assoc,inf_eq_left.mpr hHK,inf_comm]
    rw [he]
  have h2' : relDist (B x) H=relDist (B x) K0+relDist (B x⊓K0) H := by
    have hh:=relDist_inf_difference (B x) K0 H
      ⟨by unfold relFinite; infer_instance,by unfold relFinite; infer_instance⟩
      ⟨by unfold relFinite; infer_instance,by unfold relFinite; infer_instance⟩
      ⟨by unfold relFinite; infer_instance,by unfold relFinite; infer_instance⟩
    rwa [inf_eq_right.mpr hHK] at hh
  have hPx : relDist (B x) K0≤finrank K (V⧸K0)-s := by
    have hh:=Subspace.finrank_add_finrank_dualAnnihilator_eq ((B x).map K0.mkQ)
    have hs:=hsmin x
    unfold relDist
    omega
  have hb:=hbound x
  rw [←relDist_eq_dist,←relDist_eq_dist,h1',h1,h2',h2]
  exact ⟨hb.1.trans hk', (Nat.add_le_add hPx hb.2).trans hremain⟩

end DotExplore.MultiOrbit

end
