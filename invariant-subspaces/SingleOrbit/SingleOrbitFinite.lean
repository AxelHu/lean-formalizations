module
public import SingleOrbit.SingleOrbitBounds
public import FractionalOrbit.PackingBest

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.SingleOrbit
open DotExplore.Packing
variable {K V I G : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V] [Fintype I]

theorem loss_submodular (B : I→Submodule K V) (p : I→ℝ) (l : ℝ)
    (hp : ∀ i,0≤p i) (hnorm : ∑ i,p i=1) (A C : Submodule K V) :
    loss B p l (A⊓C)+loss B p l (A⊔C)≤loss B p l A+loss B p l C := by
  simp_rw [loss_expand B p l _ hnorm]
  have hdim : (finrank K (A⊔C : Submodule K V):ℝ)+finrank K (A⊓C : Submodule K V)=
      (finrank K A:ℝ)+finrank K C := by exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A C
  have hh : ∑ i,p i*((finrank K (B i⊓A : Submodule K V):ℝ)+finrank K (B i⊓C : Submodule K V))≤
      ∑ i,p i*((finrank K (B i⊓(A⊓C) : Submodule K V):ℝ)+finrank K (B i⊓(A⊔C) : Submodule K V)) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    exact_mod_cast profile_super B A C i
  simp_rw [mul_add,Finset.sum_add_distrib] at hh
  have hh2 := congrArg (fun x : ℝ => (1-l)*x) hdim
  nlinarith [hh2]

/-- A finite profile list makes the minimum of the actual loss attained. -/
theorem loss_min_exists (B : I→Submodule K V) (p : I→ℝ) (l : ℝ)
    (hnorm : ∑ i,p i=1) :
    ∃ H : Submodule K V,∀ S : Submodule K V,loss B p l H≤loss B p l S := by
  classical
  let R := (finite_profiles B).toFinset
  let f : ((I→ℕ)×ℕ)→ℝ := fun c=>l*(∑ i,p i*(finrank K (B i):ℝ))+
    (1-l)*(c.2:ℝ)-∑ i,p i*(c.1 i:ℝ)
  have hR (A : Submodule K V) : (profile B A,finrank K A)∈R :=
    (Set.Finite.mem_toFinset _).mpr ⟨A,rfl⟩
  have hQ : (R.image f).Nonempty := ⟨_,Finset.mem_image.mpr ⟨_,hR ⊥,rfl⟩⟩
  let m := (R.image f).min' hQ
  obtain ⟨c,hc,hcm⟩ := Finset.mem_image.mp (Finset.min'_mem _ hQ)
  obtain ⟨H,hH⟩ := (Set.Finite.mem_toFinset _).mp hc
  have he (A : Submodule K V) : loss B p l A=f (profile B A,finrank K A) := by
    rw [loss_expand B p l A hnorm]
    rfl
  refine ⟨H,?_⟩
  intro S
  change (profile B H,finrank K H)=c at hH
  rw [he,he,hH,hcm]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_,hR S,rfl⟩)

theorem least_loss_min (B : I→Submodule K V) (p : I→ℝ) (l : ℝ)
    (hp : ∀ i,0≤p i) (hnorm : ∑ i,p i=1) :
    ∃ H : Submodule K V,(∀ S,loss B p l H≤loss B p l S) ∧
      ∀ C : Submodule K V,(∀ S,loss B p l C≤loss B p l S)→H≤C := by
  classical
  obtain ⟨A,hA⟩ := loss_min_exists B p l hnorm
  let P : ℕ→Prop := fun n=>∃ H : Submodule K V,(∀ S,loss B p l H≤loss B p l S)∧finrank K H=n
  have hex : ∃ n,P n := ⟨finrank K A,A,hA,rfl⟩
  obtain ⟨H,hH,hdim⟩ := Nat.find_spec hex
  refine ⟨H,hH,?_⟩
  intro C hC
  have hh := loss_submodular B p l hp hnorm H C
  have hmin : ∀ S,loss B p l (H⊓C)≤loss B p l S := by
    intro S
    have h1 := hH (H⊔C)
    have h2 := hC S
    linarith
  have hd : finrank K H≤finrank K (H⊓C : Submodule K V) := by
    rw [hdim]
    exact Nat.find_min' hex ⟨H⊓C,hmin,rfl⟩
  have he : H⊓C=H := Submodule.eq_of_le_of_finrank_eq inf_le_left
    (le_antisymm (Submodule.finrank_mono inf_le_left) hd)
  exact he ▸ inf_le_right

omit [Fintype I] [FiniteDimensional K V] in
theorem dist_map_equiv (e : V≃ₗ[K]V) (A B : Submodule K V) :
    dist (A.map e.toLinearMap) (B.map e.toLinearMap)=dist A B := by
  unfold dist
  have he : (A⊓B).map e.toLinearMap=A.map e.toLinearMap⊓B.map e.toLinearMap := by
    rw [Submodule.map_inf_eq_map_inf_comap,Submodule.comap_map_eq_of_injective e.injective]
  rw [← he, (Submodule.equivMapOfInjective _ e.injective A).finrank_eq.symm,
    (Submodule.equivMapOfInjective _ e.injective (A⊓B)).finrank_eq.symm]

omit [FiniteDimensional K V] in
theorem uniform_loss_equiv (B : I→Submodule K V) (l : ℝ) (e : V≃ₗ[K]V)
    (π : Equiv.Perm I) (hm : ∀ i,(B i).map e.toLinearMap=B (π i)) (S : Submodule K V) :
    loss B (fun _=>1/(Fintype.card I:ℝ)) l (S.map e.toLinearMap)=
      loss B (fun _=>1/(Fintype.card I:ℝ)) l S := by
  unfold loss
  have he := Fintype.sum_equiv π
    (fun i=> (1/(Fintype.card I:ℝ))*(l*(dist (B i) S:ℝ)+(1-l)*(dist S (B i):ℝ)))
    (fun i=> (1/(Fintype.card I:ℝ))*(l*(dist (B i) (S.map e.toLinearMap):ℝ)+
      (1-l)*(dist (S.map e.toLinearMap) (B i):ℝ))) (fun i=>by
      rw [← hm i,dist_map_equiv,dist_map_equiv])
  exact he.symm

theorem pick_window (k : ℕ) (hk : 1≤k) :
    ∃ l : ℝ,0<l ∧ (k:ℝ)<l*((k:ℝ)^2+1) ∧
      l<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1) := by
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have h1 : 0<(k:ℝ)^2+1 := by positivity
  have h2 : 0<(k:ℝ)^2+(k:ℝ)+1 := by positivity
  have hlt : (k:ℝ)/((k:ℝ)^2+1)<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1) := by
    apply (div_lt_div_iff₀ h1 h2).2
    nlinarith
  let l:=((k:ℝ)/((k:ℝ)^2+1)+((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1))/2
  have hl : (k:ℝ)/((k:ℝ)^2+1)<l := by unfold l; linarith
  refine ⟨l,lt_of_le_of_lt (by positivity) hl, (div_lt_iff₀ h1).mp hl,?_⟩
  unfold l
  linarith

/-- A finite indexed transitive family under linear equivalences.
The equivariance data arise from any finite group orbit, even if
the acting group itself is infinite. -/
theorem finite_single_orbit_bounds [Nonempty I] (B : I→Submodule K V)
    (T : G→V≃ₗ[K]V) (π : G→Equiv.Perm I)
    (hm : ∀ g i,(B i).map (T g).toLinearMap=B (π g i))
    (htrans : ∀ i j,∃ g,π g i=j)
    (k : ℕ) (hpair : ∀ i j,dist (B i) (B j)≤k) :
    ∃ H : Submodule K V,(∀ g,H.map (T g).toLinearMap=H) ∧
      ∀ i,dist H (B i)≤k ∧ dist (B i) H≤k^2 := by
  classical
  by_cases hk : k=0
  · subst k
    let i0 : I:=Classical.choice inferInstance
    have hzero (X Y : Submodule K V) (h : dist X Y≤0) : X≤Y := by
      unfold dist at h
      have hh := Submodule.finrank_mono (inf_le_left : X⊓Y≤X)
      have hr : finrank K (X⊓Y : Submodule K V)=finrank K X := by omega
      have he := Submodule.eq_of_le_of_finrank_eq inf_le_left hr
      rw [← he]
      exact inf_le_right
    have he (i : I) : B i=B i0 :=
      le_antisymm (hzero _ _ (hpair i i0)) (hzero _ _ (hpair i0 i))
    refine ⟨B i0,fun g=> (hm g i0).trans (he _),fun i=>?_⟩
    rw [he i]
    unfold dist
    rw [inf_idem]
    simp
  obtain ⟨l,hl,hlo,hhi⟩ := pick_window k (by omega)
  let p : I→ℝ := fun _=>1/(Fintype.card I:ℝ)
  have hcard : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : ∀ i,0≤p i := fun _=>by unfold p; positivity
  have hnorm : ∑ i,p i=1 := by unfold p; simp
  obtain ⟨H,hH,hleast⟩ := least_loss_min B p l hp hnorm
  have hInv (g : G) : H.map (T g).toLinearMap=H := by
    have he := uniform_loss_equiv B l (T g) (π g) (hm g) H
    change loss B p l (H.map (T g).toLinearMap)=loss B p l H at he
    have hmin : ∀ S,loss B p l (H.map (T g).toLinearMap)≤loss B p l S := by
      intro S; rw [he]; exact hH S
    have hle := hleast _ hmin
    have hr : finrank K H=finrank K (H.map (T g).toLinearMap) :=
      (Submodule.equivMapOfInjective _ (T g).injective H).finrank_eq
    exact (Submodule.eq_of_le_of_finrank_eq hle hr).symm
  let i0 : I := Classical.choice inferInstance
  let a:=dist H (B i0)
  have ha (i : I) : dist H (B i)=a := by
    obtain ⟨g,hg⟩ := htrans i0 i
    rw [← hg,← hm g i0,← hInv g,dist_map_equiv]
  refine ⟨H,hInv,?_⟩
  intro i
  exact near_single_orbit_bounds B p l 0 hp hnorm hl le_rfl H (B i) a k (by omega)
    ha (ha i) hpair (hpair i) (fun S=>by simpa using hH S)
    (by simpa using hlo) (by simpa using hhi)

end DotExplore.SingleOrbit

end
