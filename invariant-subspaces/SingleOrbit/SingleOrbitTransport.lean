module
public import SingleOrbit.SingleOrbitRelative

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.SingleOrbit
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

noncomputable def relLoss (B : I→Submodule K V) (p : I→ℝ) (l : ℝ) (S : Submodule K V) : ℝ :=
  ∑ i,p i*(l*(relDist (B i) S:ℝ)+(1-l)*(relDist S (B i):ℝ))

/-- Transport the finite certificate through an actual common quotient.
All relevant images are finite-dimensional, but V and H may be infinite. -/
theorem relative_bounds_common_quotient (B : I→Submodule K V) (p : I→ℝ) (l ε : ℝ)
    (hp : ∀ i,0≤p i) (hnorm : ∑ i,p i=1) (hl : 0<l) (hε : 0≤ε)
    (H A C : Submodule K V) (a k : ℕ) (hk : 1≤k)
    (hCH : C≤H) (hCA : C≤A) (hCB : ∀ i,C≤B i)
    (hHfin : relFinite H C) (hAfin : relFinite A C) (hBfin : ∀ i,relFinite (B i) C)
    (ha : ∀ i,relDist H (B i)=a) (hA : relDist H A=a)
    (hpair : ∀ i j,relDist (B i) (B j)≤k) (hpairA : ∀ i,relDist A (B i)≤k)
    (hnear : ∀ S : Submodule K V,relFinite S H→ relFinite H S→
      relLoss B p l H≤relLoss B p l S+ε)
    (hlo : (k:ℝ)+ε<l*((k:ℝ)^2+1))
    (hhi : l+ε<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)) :
    relDist H A≤k ∧ relDist A H≤k^2 := by
  classical
  let Hq:=H.map C.mkQ
  let Aq:=A.map C.mkQ
  let Bq : I→Submodule K (V⧸C) := fun i=>(B i).map C.mkQ
  let : FiniteDimensional K Hq := hHfin
  let : FiniteDimensional K Aq := hAfin
  let : ∀ i,FiniteDimensional K (Bq i) := hBfin
  let Z:=Hq⊔Aq⊔(⨆ i,Bq i)
  let : FiniteDimensional K Z := by unfold Z; infer_instance
  let H' := Hq.comap Z.subtype
  let A' := Aq.comap Z.subtype
  let B' : I→Submodule K Z := fun i=>(Bq i).comap Z.subtype
  have hHZ : Hq≤Z := le_sup_left.trans le_sup_left
  have hAZ : Aq≤Z := le_sup_right.trans le_sup_left
  have hBZ (i : I) : Bq i≤Z := (le_iSup Bq i).trans le_sup_right
  have hmH : H'.map Z.subtype=H.map C.mkQ := by
    apply Submodule.map_comap_eq_of_le
    rw [Submodule.range_subtype]; exact hHZ
  have hmA : A'.map Z.subtype=Aq := by
    apply Submodule.map_comap_eq_of_le
    rw [Submodule.range_subtype]; exact hAZ
  have hmB (i : I) : (B' i).map Z.subtype=Bq i := by
    apply Submodule.map_comap_eq_of_le
    rw [Submodule.range_subtype]; exact hBZ i
  have hkerZ : LinearMap.ker Z.subtype=⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
  have hdist (X Y : Submodule K V) (X' Y' : Submodule K Z)
      (hX : X'.map Z.subtype=X.map C.mkQ) (hY : Y'.map Z.subtype=Y.map C.mkQ)
      (hCY : C≤Y) : dist X' Y'=relDist X Y := by
    rw [← relDist_eq_dist,← relDist_map Z.subtype X' Y' (by rw [hkerZ]; exact bot_le),hX,hY]
    exact relDist_map C.mkQ X Y (by rw [Submodule.ker_mkQ]; exact hCY)
  have ha' (i : I) : dist H' (B' i)=a := by
    rw [hdist H (B i) H' (B' i) hmH (hmB i) (hCB i)]
    exact ha i
  have hA' : dist H' A'=a := by rw [hdist H A H' A' hmH hmA hCA,hA]
  have hpair' (i j : I) : dist (B' i) (B' j)≤k := by
    rw [hdist (B i) (B j) (B' i) (B' j) (hmB i) (hmB j) (hCB j)]
    exact hpair i j
  have hpairA' (i : I) : dist A' (B' i)≤k := by
    rw [hdist A (B i) A' (B' i) hmA (hmB i) (hCB i)]
    exact hpairA i
  have hnear' (S' : Submodule K Z) : loss B' p l H'≤loss B' p l S'+ε := by
    let S : Submodule K V := (S'.map Z.subtype).comap C.mkQ
    have hCS : C≤S := Submodule.le_comap_mkQ C _
    have hmS : S'.map Z.subtype=S.map C.mkQ := by
      dsimp [S]
      rw [Submodule.map_comap_eq_of_surjective C.mkQ_surjective]
    have hfinS : relFinite S H := by
      apply (relFinite_map C.mkQ S H (by rw [Submodule.ker_mkQ]; exact hCH)).mp
      rw [←hmS,←hmH]
      apply (relFinite_map Z.subtype S' H' (by rw [hkerZ]; exact bot_le)).mpr
      unfold relFinite
      infer_instance
    have hfinH : relFinite H S := by
      apply (relFinite_map C.mkQ H S (by rw [Submodule.ker_mkQ]; exact hCS)).mp
      rw [←hmS,←hmH]
      apply (relFinite_map Z.subtype H' S' (by rw [hkerZ]; exact bot_le)).mpr
      unfold relFinite
      infer_instance
    have hL (Y : Submodule K V) (Y' : Submodule K Z)
        (hCY : C≤Y) (hmY : Y'.map Z.subtype=Y.map C.mkQ) :
        loss B' p l Y'=relLoss B p l Y := by
      unfold loss relLoss
      apply Finset.sum_congr rfl
      intro i _
      rw [hdist (B i) Y (B' i) Y' (hmB i) hmY hCY,
        hdist Y (B i) Y' (B' i) hmY (hmB i) (hCB i)]
    rw [hL H H' hCH hmH,hL S S' hCS hmS]
    exact hnear S hfinS hfinH
  have hh := near_single_orbit_bounds B' p l ε hp hnorm hl hε H' A' a k hk
    ha' hA' hpair' hpairA' hnear' hlo hhi
  rw [hdist H A H' A' hmH hmA hCA,hdist A H A' H' hmA hmH hCH] at hh
  exact hh

/-- Original commensurability assumptions on the finite certificate
suffice to produce the common finite-dimensional quotient. -/
theorem relative_near_bounds (B : I→Submodule K V) (p : I→ℝ) (l ε : ℝ)
    (hp : ∀ i,0≤p i) (hnorm : ∑ i,p i=1) (hl : 0<l) (hε : 0≤ε)
    (H A : Submodule K V) (a k : ℕ) (hk : 1≤k)
    (hfinite : ∀ X Y : Submodule K V,
      (X=H ∨ X=A ∨ ∃ i,X=B i)→ (Y=H ∨ Y=A ∨ ∃ i,Y=B i)→ relFinite X Y)
    (ha : ∀ i,relDist H (B i)=a) (hA : relDist H A=a)
    (hpair : ∀ i j,relDist (B i) (B j)≤k) (hpairA : ∀ i,relDist A (B i)≤k)
    (hnear : ∀ S : Submodule K V,relFinite S H→ relFinite H S→
      relLoss B p l H≤relLoss B p l S+ε)
    (hlo : (k:ℝ)+ε<l*((k:ℝ)^2+1))
    (hhi : l+ε<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)) :
    relDist H A≤k ∧ relDist A H≤k^2 := by
  let F : (Unit⊕Unit)⊕I→Submodule K V := Sum.elim (Sum.elim (fun _=>H) (fun _=>A)) B
  let C:=⨅ j,F j
  have hCH : C≤H := iInf_le F (Sum.inl (Sum.inl ()))
  have hCA : C≤A := iInf_le F (Sum.inl (Sum.inr ()))
  have hCB (i : I) : C≤B i := iInf_le F (Sum.inr i)
  have hmember (j : (Unit⊕Unit)⊕I) : F j=H ∨ F j=A ∨ ∃ i,F j=B i := by
    rcases j with (u|u)|i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨i,rfl⟩)
  apply relative_bounds_common_quotient B p l ε hp hnorm hl hε H A C a k hk hCH hCA hCB
    _ _ _ ha hA hpair hpairA hnear hlo hhi
  · exact relFinite_iInf H F (fun j=>hfinite H (F j) (Or.inl rfl) (hmember j))
  · exact relFinite_iInf A F (fun j=>hfinite A (F j) (Or.inr (Or.inl rfl)) (hmember j))
  · intro i
    exact relFinite_iInf (B i) F (fun j=>hfinite (B i) (F j) (Or.inr (Or.inr ⟨i,rfl⟩)) (hmember j))

end DotExplore.SingleOrbit

end
