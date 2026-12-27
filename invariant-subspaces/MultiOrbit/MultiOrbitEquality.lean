module
public import MultiOrbit.MultiOrbitIrreducible
public import FractionalOrbit.DesignOrbit

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.MultiOrbit
open AdaptiveWords DotExplore.Packing DotExplore.SingleOrbit
variable {K V I X : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V]

/-- Sharpness confines the entire original mixed-rank family to two
possible dimensions. At the larger ambient dimension it cannot be
mixed-rank, and a symmetric projective-plane design must exist. -/
theorem irreducible_sharp_profile (B : X→Submodule K V)
    (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (hirr : irreducible (fun i=>(T i).toLinearMap))
    (k : ℕ) (hk : 2≤k) (hpair : ∀ x y,dist (B x) (B y)≤k)
    (x y : X) (hax : k<finrank K (B x).dualAnnihilator)
    (hby : finrank K (B y)=k^2) :
    (finrank K V=k^2+k ∧ ∀ z,finrank K (B z).dualAnnihilator=k ∨
      finrank K (B z).dualAnnihilator=k+1) ∨
    (finrank K V=k^2+k+1 ∧ (∀ z,finrank K (B z).dualAnnihilator=k+1) ∧
      HasIncidenceDesign (k+1) 1) := by
  have h := (irreducible_mixed_rank_bound B T π hm hirr k hpair x y hax).2 hk hby
  have hmax (z : X) : finrank K (B z)≤k^2 :=
    (irreducible_mixed_rank_bound B T π hm hirr k hpair x z hax).1
  have hcodim (z : X) : finrank K (B z).dualAnnihilator≤k+1 := by
    by_contra! hn
    exact (by omega : finrank K (B z).dualAnnihilator≠k+1)
      ((irreducible_mixed_rank_bound B T π hm hirr k hpair z y (by omega)).2 hk hby).1
  have hdim (z : X) := Subspace.finrank_add_finrank_dualAnnihilator_eq (B z)
  rcases h.2 with hD|hD
  · left
    refine ⟨hD,fun z=>?_⟩
    have h1:=hmax z
    have h2:=hcodim z
    have h3:=hdim z
    omega
  · right
    have hU (z : X) : finrank K (B z).dualAnnihilator=k+1 := by
      have h1:=hmax z
      have h2:=hcodim z
      have h3:=hdim z
      omega
    refine ⟨hD,hU,?_⟩
    by_contra hno
    let U (z : X):=(B z).dualAnnihilator
    let T' (i : I):=(T i).toLinearMap.dualMap
    have hT' : ∀ i,Function.Injective (T' i) := fun i=>LinearMap.dualMap_injective_of_surjective (T i).surjective
    have hI' : irreducible T' := dual_irreducible _ hirr
    have hm' (i : I) (z : X) : ∃ w,(U z).map (T' i)=U w :=
      ⟨(π i).symm z,dual_map_family B (T i) (π i) (hm i) z⟩
    let n:=k^2+k
    have hα : ((n+1:ℕ):ℚ)=((k+1:ℕ):ℚ)*((((k+1:ℕ):ℚ)-1)/(1:ℚ)+1/((k+1:ℕ):ℚ)) := by
      unfold n
      push_cast
      have hn : (k:ℚ)+1≠0 := by positivity
      field_simp
      ring
    have hp (l m : List I) : 1≤finrank K ((U x).map (word T' l)⊓(U x).map (word T' m) :
        Submodule K (Module.Dual K V)) := by
      obtain ⟨z,hz⟩:=word_family U T' hm' x l
      obtain ⟨w,hw⟩:=word_family U T' hm' x m
      rw [hz,hw]
      have hh:=dual_cross (B z) (B w) k (hpair w z)
      rw [hU z] at hh
      simpa [U] using hh
    obtain ⟨H,hfH,hdH,hInv,hnz⟩ := invariant_obstacle_no_design T' hT' (U x) (k+1) 1 n
      (by omega) (by decide) (by omega) (hU x) (by dsimp [n]; nlinarith)
      (by dsimp [n]; nlinarith) hα hno hp
    rcases hI' H hInv with he|he
    · rw [he,inf_bot_eq] at hnz
      exact hnz rfl
    · rw [he,finrank_top,Subspace.dual_finrank_eq,hD] at hdH
      exact (lt_irrefl _ hdH)

/-- Uniform law on any finite equivariant family in an irreducible
space has the exact all-test intersection bound. The family may have
mixed ranks and several orbits. No amenability or finiteness of the
acting group is needed, only the finite indexed family. -/
theorem uniform_irreducible_density [Fintype X] [Nonempty X]
    (U : X→Submodule K V)
    (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(U x).map (T i).toLinearMap=U (π i x))
    (hirr : irreducible (fun i=>(T i).toLinearMap))
    (hD : 0<finrank K V) (A : Submodule K V) :
    (∑ x,(finrank K (U x⊓A : Submodule K V):ℝ))≤
      (∑ x,(finrank K (U x):ℝ))*(finrank K A:ℝ)/(finrank K V:ℝ) := by
  classical
  let c : ℝ:=(Fintype.card X:ℝ)
  have hc : 0<c := by unfold c; exact_mod_cast (Fintype.card_pos (α:=X))
  let p : X→ℝ := fun _=>1/c
  have hp : ∀ x,0≤p x := fun _=>by unfold p; positivity
  have hnorm : ∑ x,p x=1 := by unfold p c; simp
  let r:=∑ x,p x*(finrank K (U x):ℝ)
  let D:=(finrank K V:ℝ)
  have hDp : 0<D := by unfold D; exact_mod_cast hD
  let l:=1-r/D
  obtain ⟨H,hmin,hleast⟩:=least_loss_min U p l hp hnorm
  have hinv (i : I) : H.map (T i).toLinearMap=H := by
    have he := uniform_loss_equiv U l (T i) (π i) (hm i) H
    change loss U p l (H.map (T i).toLinearMap)=loss U p l H at he
    have hmin' (S : Submodule K V) : loss U p l (H.map (T i).toLinearMap)≤loss U p l S := by
      rw [he]
      exact hmin S
    have hle:=hleast _ hmin'
    have hdim := (Submodule.equivMapOfInjective _ (T i).injective H).finrank_eq
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm
  have hH : loss U p l H=l*r := by
    rcases hirr H (fun i=>(hinv i).le) with he|he
    · rw [he,loss_expand U p l _ hnorm]
      have hh (i : X) : finrank K (U i⊓(⊥ : Submodule K V) : Submodule K V)=0 := by rw [inf_bot_eq,finrank_bot]
      simp_rw [hh]
      simp [r]
    · rw [he,loss_expand U p l _ hnorm]
      have hh (i : X) : finrank K (U i⊓(⊤ : Submodule K V) : Submodule K V)=finrank K (U i) := by rw [inf_top_eq]
      simp_rw [hh,finrank_top]
      change l*r+(1-l)*D-r=l*r
      unfold l
      field_simp
      ring
  have ha:=hmin A
  rw [hH,loss_expand U p l A hnorm] at ha
  change l*r≤l*r+(1-l)*(finrank K A:ℝ)-∑ x,p x*(finrank K (U x⊓A:Submodule K V):ℝ) at ha
  have hineq : ∑ x,p x*(finrank K (U x⊓A:Submodule K V):ℝ)≤r/D*(finrank K A:ℝ) := by
    unfold l at ha
    linarith
  have hleft : ∑ x,p x*(finrank K (U x⊓A:Submodule K V):ℝ)=
      (∑ x,(finrank K (U x⊓A:Submodule K V):ℝ))/c := by
    unfold p
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  have hr : r=(∑ x,(finrank K (U x):ℝ))/c := by
    unfold r p
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  rw [hleft,hr] at hineq
  apply (div_le_div_iff_of_pos_right hc).mp
  convert hineq using 1; unfold D; field_simp

/-- If the dimension-product bound is attained and a finite family
has a uniform irreducible action, every cross intersection is
exactly t, not just a mean. -/
theorem uniform_cross_equality [Fintype X] [Nonempty X]
    (U : X→Submodule K V)
    (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(U x).map (T i).toLinearMap=U (π i x))
    (hirr : irreducible (fun i=>(T i).toLinearMap))
    (hD : 0<finrank K V) (A : Submodule K V) (r t : ℕ)
    (hr : ∀ x,finrank K (U x)=r)
    (hc : ∀ x,t≤finrank K (U x⊓A : Submodule K V))
    (he : finrank K V*t=r*finrank K A) :
    ∀ x,finrank K (U x⊓A : Submodule K V)=t := by
  classical
  have hh:=uniform_irreducible_density U T π hm hirr hD A
  simp_rw [hr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hD' : 0<(finrank K V:ℝ) := by exact_mod_cast hD
  have he' : (finrank K V:ℝ)*t=(r:ℝ)*finrank K A := by exact_mod_cast he
  have hbound : (∑ x,(finrank K (U x⊓A:Submodule K V):ℝ))≤(Fintype.card X:ℝ)*t := by
    apply hh.trans
    rw [mul_assoc,←he']
    field_simp
    exact le_rfl
  intro x
  apply le_antisymm _ (hc x)
  by_contra! hn
  have hs : (∑ _ : X,(t:ℝ))<∑ z,(finrank K (U z⊓A:Submodule K V):ℝ) := by
    apply Finset.sum_lt_sum (fun z _=>by exact_mod_cast hc z)
    exact ⟨x,Finset.mem_univ _,by exact_mod_cast hn⟩
  simp at hs
  linarith

/-- In the lower-dimensional sharp mixed-rank regime, a finite
high-codimension subfamily has exact one-dimensional cross
intersections with every low-codimension member of the primal family. -/
theorem finite_sharp_mixed_cross [Fintype X]
    (B : X→Submodule K V)
    (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (hirr : irreducible (fun i=>(T i).toLinearMap))
    (k : ℕ) (hk : 0<k) (hD : finrank K V=k^2+k)
    (hpair : ∀ x y,dist (B x) (B y)≤k)
    (x y : X) (hx : finrank K (B x).dualAnnihilator=k+1)
    (hy : finrank K (B y).dualAnnihilator=k) :
    finrank K ((B x).dualAnnihilator⊓(B y).dualAnnihilator :
      Submodule K (Module.Dual K V))=1 := by
  classical
  let U (z : X):=(B z).dualAnnihilator
  let T' (i : I):=(T i).toLinearMap.dualMap
  have hI' : irreducible T' := dual_irreducible _ hirr
  let E (i : I) : Module.Dual K V ≃ₗ[K] Module.Dual K V :=
    LinearEquiv.ofBijective (T' i) ⟨LinearMap.dualMap_injective_of_surjective (T i).surjective,
      LinearMap.dualMap_surjective_of_injective (T i).injective⟩
  have hm' (i : I) (z : X) : (U z).map (E i).toLinearMap=U ((π i).symm z) :=
    dual_map_family B (T i) (π i) (hm i) z
  let P (z : X) : Prop := finrank K (U z)=k+1
  let Y := {z : X // P z}
  have hY : Nonempty Y := ⟨⟨x,hx⟩⟩
  have hp (i : I) (z : X) : P z↔P ((π i).symm z) := by
    have hh := (Submodule.equivMapOfInjective _ (E i).injective (U z)).finrank_eq
    rw [hm' i z] at hh
    unfold P
    rw [hh]
  let π' (i : I) : Equiv.Perm Y := (π i).symm.subtypeEquiv (hp i)
  let W (z : Y) := U z.val
  have hr (z : Y) : finrank K (W z)=k+1 := z.property
  have hcross (z : Y) : 1≤finrank K (W z⊓U y : Submodule K (Module.Dual K V)) := by
    have hh:=dual_cross (B z.val) (B y) k (hpair y z.val)
    change finrank K (W z)-k≤_ at hh
    rw [hr] at hh
    simpa [W,U] using hh
  have hD' : 0<finrank K (Module.Dual K V) := by
    rw [Subspace.dual_finrank_eq,hD]
    omega
  have he : finrank K (Module.Dual K V)*1=(k+1)*finrank K (U y) := by
    rw [Subspace.dual_finrank_eq,hD]
    change _=(k+1)*finrank K (B y).dualAnnihilator
    rw [hy]
    ring
  have h := uniform_cross_equality W E π' (fun i z=>hm' i z.val) hI' hD' (U y)
    (k+1) 1 hr hcross he ⟨x,hx⟩
  exact h

end DotExplore.MultiOrbit

end
