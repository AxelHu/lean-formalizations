module
public import MultiOrbit.MultiOrbitQuotientBudget
public import MultiOrbit.MultiOrbitIrreducible

@[expose] public section

open Module
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit AdaptiveWords DotExplore.Packing
variable {K V I X : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Actual induced linear equivalence on a finite-dimensional invariant
quotient. The representative maps are invertible; this is not an
abstract permutation of quotient points. -/
noncomputable def quotientEquiv (K0 : Submodule K V)
    [FiniteDimensional K (V⧸K0)] (e : V≃ₗ[K]V)
    (hK : K0.map e.toLinearMap=K0) : (V⧸K0)≃ₗ[K](V⧸K0) := by
  have hle : K0≤K0.comap e.toLinearMap:=Submodule.map_le_iff_le_comap.mp hK.le
  let f:=K0.mapQ K0 e.toLinearMap hle
  have hcomap : K0.comap e.toLinearMap=K0 := by
    have hh:=congrArg (Submodule.comap e.toLinearMap) hK
    rw [Submodule.comap_map_eq_of_injective e.injective] at hh
    exact hh.symm
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    dsimp [f]
    rw [Submodule.ker_mapQ,hcomap,Submodule.mkQ_map_self]
  exact LinearEquiv.ofBijective f ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem quotientEquiv_mkQ (K0 : Submodule K V) [FiniteDimensional K (V⧸K0)]
    (e : V≃ₗ[K]V) (hK : K0.map e.toLinearMap=K0) :
    (quotientEquiv K0 e hK).toLinearMap.comp K0.mkQ=K0.mkQ.comp e.toLinearMap := by
  rfl

/-- Saturation in a sufficiently large irreducible quotient gives a
genuine invariant kernel witness in the original (possibly reducible,
possibly infinite-dimensional) space. The whole original family can
have mixed quotient ranks and arbitrarily many orbits. -/
theorem critical_quotient_quadratic
    (B : X→Submodule K V) (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (K0 : Submodule K V) [FiniteDimensional K (V⧸K0)]
    (hK : ∀ i,K0.map (T i).toLinearMap=K0)
    (hirr : irreducible (fun i=>(quotientEquiv K0 (T i) (hK i)).toLinearMap))
    (k : ℕ) (hk : 1≤k) (hf : ∀ x y,relFinite (B x) (B y))
    (hd : ∀ x y,relDist (B x) (B y)≤k)
    (x0 : X) (r : ℕ) (hr : k<r)
    (hr0 : finrank K ((B x0).map K0.mkQ).dualAnnihilator=r)
    (hrmax : ∀ x,finrank K ((B x).map K0.mkQ).dualAnnihilator≤r)
    (hthreshold : 2*r^2<finrank K (V⧸K0)*(2*(r-k)+1)) :
    ∃ H : Submodule K V,H=B x0⊓K0 ∧ (∀ i,H.map (T i).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧
        relDist H (B x)≤k ∧ relDist (B x) H≤k^2 := by
  classical
  let P (x : X):=(B x).map K0.mkQ
  let E (i : I):=quotientEquiv K0 (T i) (hK i)
  have hmP (i : I) (x : X) : (P x).map (E i).toLinearMap=P (π i x) := by
    unfold P E
    rw [←Submodule.map_comp,quotientEquiv_mkQ,Submodule.map_comp,hm i x]
  have hproj (x y : X) : dist (P x) (P y)≤k := by
    have hh:=quotient_kernel_distance_budget (B x) (B y) K0 (hf x y)
    change relDist (B x⊓K0) (B y⊓K0)+relDist (P x) (P y)≤relDist (B x) (B y) at hh
    rw [relDist_eq_dist (P x) (P y)] at hh
    have hb:=hd x y
    omega
  let U (x : X):=(P x).dualAnnihilator
  have hrU0 : finrank K (U x0)=r := hr0
  let T' (i : I):=(E i).toLinearMap.dualMap
  have hT' : ∀ i,Function.Injective (T' i) := fun i=>LinearMap.dualMap_injective_of_surjective (E i).surjective
  have hI' : irreducible T' := dual_irreducible _ hirr
  have hm' (i : I) (x : X) : ∃ y,(U x).map (T' i)=U y :=
    ⟨(π i).symm x,dual_map_family P (E i) (π i) (hmP i) x⟩
  let t:=r-k
  have ht : 0<t := by omega
  have hD' : 1<finrank K (Module.Dual K (V⧸K0)) := by
    have hh := Submodule.finrank_le (U x0)
    rw [hrU0] at hh
    omega
  have hth : 2*r^2<finrank K (Module.Dual K (V⧸K0))*(2*t+1) := by
    rw [Subspace.dual_finrank_eq]
    exact hthreshold
  have hcross (x : X) (w : List I) : t≤finrank K ((U x0).map (word T' w)⊓U x :
      Submodule K (Module.Dual K (V⧸K0))) := by
    obtain ⟨z,hz⟩:=word_family U T' hm' x0 w
    have hrz := (Submodule.equivMapOfInjective _ (word_injective T' hT' w) (U x0)).finrank_eq.symm
    rw [hz] at hrz ⊢
    rw [hrU0] at hrz
    have hh:=dual_cross (P z) (P x) k (hproj x z)
    change finrank K (U z)-k≤_ at hh
    rw [hrz] at hh
    exact hh
  have hcommon (x y : X) : ∃ z,finrank K (U z)=r ∧
      dist (P x) (P z)=k ∧ dist (P y) (P z)=k := by
    obtain ⟨w,hwx,hwy⟩:=irreducible_common_saturation T' hT' hI' (U x0) (U x) (U y)
      r t (by omega) hr0 (hrmax x) (hrmax y) hD' hth (hcross x) (hcross y)
    obtain ⟨z,hz⟩:=word_family U T' hm' x0 w
    rw [hz] at hwx hwy
    have hrz := (Submodule.equivMapOfInjective _ (word_injective T' hT' w) (U x0)).finrank_eq.symm
    rw [hz] at hrz
    rw [hrU0] at hrz
    refine ⟨z,hrz,?_,?_⟩
    · rw [finite_dual_distance_exact]
      change finrank K (U z)-finrank K (U x⊓U z : Submodule K (Module.Dual K (V⧸K0)))=k
      rw [inf_comm,hrz,hwx]
      omega
    · rw [finite_dual_distance_exact]
      change finrank K (U z)-finrank K (U y⊓U z : Submodule K (Module.Dual K (V⧸K0)))=k
      rw [inf_comm,hrz,hwy]
      omega
  have hkle (x y : X) (hxy : dist (P x) (P y)=k) : B x⊓K0≤B y⊓K0 := by
    apply saturated_quotient_kernel_le _ _ _ (hf x y) k (hd x y)
    rw [relDist_eq_dist]
    exact hxy
  have hsym (x y : X) (hrxy : finrank K (U x)=finrank K (U y)) :
      dist (P x) (P y)=dist (P y) (P x) := by
    rw [finite_dual_distance_exact,finite_dual_distance_exact]
    change finrank K (U y)-finrank K (U x⊓U y : Submodule K (Module.Dual K (V⧸K0)))=
      finrank K (U x)-finrank K (U y⊓U x : Submodule K (Module.Dual K (V⧸K0)))
    rw [hrxy,inf_comm]
  have hkeq (x y : X) (hx : finrank K (U x)=r) (hy : finrank K (U y)=r) : B x⊓K0=B y⊓K0 := by
    obtain ⟨z,hz,hxz,hyz⟩:=hcommon x y
    have hzx : dist (P z) (P x)=k := by rw [←hsym x z (hx.trans hz.symm),hxz]
    have hzy : dist (P z) (P y)=k := by rw [←hsym y z (hy.trans hz.symm),hyz]
    exact (le_antisymm (hkle x z hxz) (hkle z x hzx)).trans
      (le_antisymm (hkle y z hyz) (hkle z y hzy)).symm
  let H:=B x0⊓K0
  have hH (x : X) : B x⊓K0≤H := by
    obtain ⟨z,hz,hxz,h0z⟩:=hcommon x x0
    exact (hkle x z hxz).trans (le_of_eq (hkeq z x0 hz hr0))
  have hinv (i : I) : H.map (T i).toLinearMap=H := by
    unfold H
    have he : (B x0⊓K0).map (T i).toLinearMap=(B x0).map (T i).toLinearMap⊓K0.map (T i).toLinearMap := by
      rw [Submodule.map_inf_eq_map_inf_comap,Submodule.comap_map_eq_of_injective (T i).injective]
    rw [he,hm,hK]
    apply hkeq _ _ _ hr0
    have hdim := (Submodule.equivMapOfInjective _ (E i).injective (P x0)).finrank_eq
    rw [hmP i x0] at hdim
    have hh1:=Subspace.finrank_add_finrank_dualAnnihilator_eq (P x0)
    have hh2:=Subspace.finrank_add_finrank_dualAnnihilator_eq (P (π i x0))
    change finrank K (P x0)+finrank K (U x0)=_ at hh1
    change finrank K (P (π i x0))+finrank K (U (π i x0))=_ at hh2
    change finrank K (U x0)=r at hr0
    omega
  refine ⟨H,rfl,hinv,fun x=>?_⟩
  have hfH : relFinite H (B x) := relFinite_mono_left inf_le_left (hf x0 x)
  have hdH : relDist H (B x)≤k := (relDist_mono_left inf_le_left (hf x0 x)).trans (hd x0 x)
  have hC : H.comap (B x).subtype=K0.comap (B x).subtype := by
    ext v
    constructor
    · intro hv
      exact (show H≤K0 from inf_le_right) hv
    · intro hv
      exact hH x ⟨v.property,hv⟩
  have hfinQ : relFinite (B x) K0 := by unfold relFinite; infer_instance
  have hfinH : relFinite (B x) H := by
    apply (relFinite_quot _ _).mpr
    rw [hC]
    exact (relFinite_quot _ _).mp hfinQ
  have hdist : relDist (B x) H=finrank K (P x) := by
    rw [relDist_quot,hC,←relDist_quot]
    rfl
  have hb:= (irreducible_mixed_rank_bound P E π hmP hirr k hproj x0 x (by rw [hr0]; exact hr)).1
  exact ⟨hfH,hfinH,hdH,hdist.trans_le hb⟩

end DotExplore.MultiOrbit

end
