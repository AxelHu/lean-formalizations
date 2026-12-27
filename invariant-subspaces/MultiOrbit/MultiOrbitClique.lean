module
public import MultiOrbit.MultiOrbitQuotientBudget

@[expose] public section

open Module
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Any common lower bound gives a genuine rank interval. -/
theorem rank_eq_of_le {L X Y : Submodule K V} (hLX : L≤X) (hXY : X≤Y)
    (hf : relFinite Y L) (he : localRank L X=localRank L Y) : X=Y := by
  by_contra hn
  have hh:=localRank_strict L (lt_of_le_of_ne hXY hn) hLX hf
  omega

/-- A Grassmann triangle around an incomparable pair, with no ambient finiteness. -/
theorem clique_triangle (A B C : Submodule K V)
    (hfAB : commensurable A B) (hfAC : commensurable A C)
    (hfBC : commensurable B C)
    (hab : relDist A B=1) (hba : relDist B A=1)
    (hac : relDist A C≤1) (hca : relDist C A≤1)
    (hbc : relDist B C≤1) (hcb : relDist C B≤1) :
    (A⊓B≤C ∧ relDist C (A⊓B)≤1) ∨
    (C≤A⊔B ∧ relDist (A⊔B) C≤1) := by
  let L:=A⊓B⊓C
  obtain ⟨fa,fb,fc⟩:=common_triple A B C hfAB hfAC hfBC
  have la : L≤A := inf_le_left.trans inf_le_left
  have lb : L≤B := inf_le_left.trans inf_le_right
  have lc : L≤C := inf_le_right
  have fi : relFinite (A⊓B) L := relFinite_mono_left inf_le_left fa
  have fs : relFinite (A⊔B) L := relFinite_sup_left fa fb
  have ai:=localRank_distance L A B lb fa
  have bi:=localRank_distance L B A la fb
  rw [inf_comm B A] at bi
  have ac:=localRank_distance L A C lc fa
  have ca:=localRank_distance L C A la fc
  rw [inf_comm C A] at ca
  have bc:=localRank_distance L B C lc fb
  have cb:=localRank_distance L C B lb fc
  rw [inf_comm C B] at cb
  have abmod:=localRank_modular L A B lb fa fb
  have cm:=localRank_modular L (A⊓C) (B⊓C) (le_inf lb lc)
    (relFinite_mono_left inf_le_right fc) (relFinite_mono_left inf_le_right fc)
  rw [show (A⊓C)⊓(B⊓C)=L by unfold L; ac_rfl] at cm
  have lzero : localRank L L=0 := relDist_of_le_zero le_rfl
  have hjc : (A⊓C)⊔(B⊓C)≤C := sup_le inf_le_right inf_le_right
  have hjs : (A⊓C)⊔(B⊓C)≤A⊔B := sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)
  have fm:=localRank_mono L hjc fc
  have hCS:=localRank_distance L (A⊔B) C lc fs
  have hCI:=localRank_distance L C (A⊓B) (le_inf la lb) fc
  rw [show C⊓(A⊓B)=L by unfold L; ac_rfl] at hCI
  by_cases hi : A⊓B≤C
  · have hil : A⊓B=L := le_antisymm (le_inf le_rfl hi) inf_le_left
    rw [hil,lzero] at ai bi abmod
    by_cases hh : relDist C (A⊓B)≤1
    · exact Or.inl ⟨hi,hh⟩
    · have hja : A⊓C=A := by
        apply le_antisymm inf_le_left
        have hd : localRank L (A⊓C)=localRank L A := by omega
        exact (rank_eq_of_le (le_inf la lc) inf_le_left fa hd).symm.le
      have hjb : B⊓C=B := by
        have hd : localRank L (B⊓C)=localRank L B := by omega
        exact rank_eq_of_le (le_inf lb lc) inf_le_left fb hd
      rw [hja,hjb] at cm
      have hs : A⊔B≤C := by
        exact sup_le (by rw [←hja]; exact inf_le_right) (by rw [←hjb]; exact inf_le_right)
      have hc' : C=A⊔B := by
        have he : localRank L (A⊔B)=localRank L C := by omega
        exact (rank_eq_of_le (la.trans le_sup_left) hs fc he).symm
      exact Or.inr ⟨hc'.le,by rw [hc',relDist_of_le_zero le_rfl]; omega⟩
  · have hlt : L<A⊓B := lt_of_le_of_ne inf_le_left (fun h=>hi (h ▸ inf_le_right))
    have hpos:=localRank_strict L hlt le_rfl fi
    have hj : (A⊓C)⊔(B⊓C)=C := by
      apply rank_eq_of_le (le_sup_of_le_left (le_inf la lc)) hjc fc
      omega
    have hcS : C≤A⊔B := hj ▸ hjs
    rw [inf_eq_right.mpr hcS] at hCS
    exact Or.inr ⟨hcS,by omega⟩

/-- Exclusive star and exclusive top vertices cannot coexist. -/
theorem clique_conflict (A B C E : Submodule K V)
    (hfAB : commensurable A B) (hfAC : commensurable A C)
    (hfAE : commensurable A E) (hfCE : commensurable C E)
    (hab : relDist A B=1) (hba : relDist B A=1)
    (hc : A⊓B≤C) (hc1 : relDist C (A⊓B)≤1)
    (hnt : ¬(C≤A⊔B ∧ relDist (A⊔B) C≤1))
    (he : E≤A⊔B) (he1 : relDist (A⊔B) E≤1)
    (hns : ¬(A⊓B≤E ∧ relDist E (A⊓B)≤1))
    (hce : relDist C E≤1) (hec : relDist E C≤1) : False := by
  let U:=A⊓B
  let S:=A⊔B
  change U≤C at hc
  change relDist C U≤1 at hc1
  change ¬(C≤S ∧ relDist S C≤1) at hnt
  change E≤S at he
  change relDist S E≤1 at he1
  change ¬(U≤E ∧ relDist E U≤1) at hns
  have hu : U≤S := inf_le_left.trans le_sup_left
  have fU:=commens_inf_left hfAB
  have fS:=commens_sup_left hfAB
  have fCU:=commens_trans ⟨hfAC.2,hfAC.1⟩ ⟨fU.2,fU.1⟩
  have fSU:=commens_trans fS ⟨fU.2,fU.1⟩
  have fEU:=commens_trans ⟨hfAE.2,hfAE.1⟩ ⟨fU.2,fU.1⟩
  have fSC:=commens_trans fS hfAC
  have s2 : relDist S U=2 := by
    rw [relDist_chain_add (X:=S) (Y:=A) inf_le_left le_sup_left fSU.1]
    rw [show relDist S A=relDist B A from relDist_sup_base A B,
      show relDist A U=relDist A B from relDist_inf_base A B]
    omega
  have cpos : relDist C U=1 := by
    by_contra hn
    have hzero : relDist C U=0 := by omega
    have hcu := relDist_zero_le C U fCU.1 hzero
    have hcc : C=U := le_antisymm hcu hc
    -- If C=U, then E itself is a conflicting vertex.
    by_cases hue : U≤E
    · have hdist : relDist E U≤1 := by simpa [hcc] using hec
      exact hns ⟨hue,hdist⟩
    · have hdist : relDist U E≤1 := by simpa [hcc] using hce
      have fp : relDist U E≠0 := fun h=>hue (relDist_zero_le _ _ fEU.2 h)
      have fES:=commens_trans fEU ⟨fSU.2,fSU.1⟩
      have hh:=relativeHeight_diff U S E ⟨fSU.2,fSU.1⟩ ⟨fEU.2,fEU.1⟩ ⟨fES.2,fES.1⟩
      unfold relativeHeight at hh
      rw [relDist_of_le_zero hu,relDist_of_le_zero he] at hh
      have hd : relDist E U≤1 := by simpa [hcc] using hec
      omega
  have hnotle : ¬C≤S := by
    intro hcs
    have hd := relDist_chain_add hc hcs fSU.1
    exact hnt ⟨hcs,by omega⟩
  have hcap : C⊓S=U := by
    apply le_antisymm _ (le_inf hc hu)
    by_contra hn
    have hne : U≠C⊓S := fun x=>hn x.ge
    have hfin : relFinite (C⊓S) U := relFinite_mono_left inf_le_left fCU.1
    have hp : relDist (C⊓S) U≠0 := fun h=>hne (le_antisymm (le_inf hc hu) (relDist_zero_le _ _ hfin h))
    have hd:=relDist_chain_add (le_inf hc hu) inf_le_left fCU.1
    have hz : relDist C (C⊓S)=0 := by omega
    exact hnotle ((relDist_zero_le _ _ (relFinite_pair_inf (relFinite_of_le le_rfl) fSC.2) hz).trans inf_le_right)
  by_cases hue : U≤E
  · have hd : relDist E U≥2 := by by_contra hn; exact hns ⟨hue,by omega⟩
    have hcap' : E⊓C=U := by
      apply le_antisymm
      · rw [←hcap]; exact le_inf inf_le_right (inf_le_left.trans he)
      · exact le_inf hue hc
    rw [←relDist_inf_base, hcap'] at hec
    omega
  · have hcap' : C⊓E=U⊓E := by
      apply le_antisymm
      · apply le_inf _ inf_le_right
        rw [←hcap]; exact le_inf inf_le_left (inf_le_right.trans he)
      · exact le_inf (inf_le_left.trans hc) inf_le_right
    have hfin : relFinite U E := fEU.2
    have hp : relDist U E≠0 := fun h=>hue (relDist_zero_le _ _ hfin h)
    have hdiff : relDist C E=relDist C U+relDist U E := by
      rw [←relDist_inf_base C E,hcap',relDist_chain_add inf_le_left hc
        (relFinite_pair_inf fCU.1 hfCE.1),relDist_inf_base U E]
    omega

/-- Any family of actual subspaces with all ordered distances at most one
has a canonical intersection or sum that lies at distance at most one. -/
theorem clique_inter_or_sum {X : Type*} [Nonempty X] (B : X→Submodule K V)
    (hf : ∀ x y,relFinite (B x) (B y)) (hd : ∀ x y,relDist (B x) (B y)≤1) :
    (∀ x,relFinite (B x) (⨅ y,B y) ∧ relDist (B x) (⨅ y,B y)≤1) ∨
    (∀ x,relFinite (⨆ y,B y) (B x) ∧ relDist (⨆ y,B y) (B x)≤1) := by
  classical
  have hcom (x y : X) : commensurable (B x) (B y) := ⟨hf x y,hf y x⟩
  by_cases hi : ∃ x y, ¬B x≤B y ∧ ¬B y≤B x
  · obtain ⟨a,b,hab,hba⟩:=hi
    have dAB : relDist (B a) (B b)=1 := by
      have hne : relDist (B a) (B b)≠0 := fun h=>hab (relDist_zero_le _ _ (hf a b) h)
      have h:=hd a b
      omega
    have dBA : relDist (B b) (B a)=1 := by
      have hne : relDist (B b) (B a)≠0 := fun h=>hba (relDist_zero_le _ _ (hf b a) h)
      have h:=hd b a
      omega
    let U:=B a⊓B b
    let S:=B a⊔B b
    have ht (x : X) : (U≤B x ∧ relDist (B x) U≤1) ∨
        (B x≤S ∧ relDist S (B x)≤1) :=
      clique_triangle _ _ _ (hcom a b) (hcom a x) (hcom b x) dAB dBA
        (hd a x) (hd x a) (hd b x) (hd x b)
    by_cases hs : ∀ x,U≤B x ∧ relDist (B x) U≤1
    · left
      intro x
      have hU : U≤⨅ y,B y := le_iInf fun y=>(hs y).1
      have fU : relFinite (B x) U := relFinite_pair_inf (hf x a) (hf x b)
      exact ⟨(relFinite_triangle fU (relFinite_of_le hU)).1,
        (relDist_mono_right_of_finite _ hU fU).trans (hs x).2⟩
    · rw [not_forall] at hs
      obtain ⟨e,he⟩:=hs
      have hE := (ht e).resolve_left he
      have hS : ∀ x,B x≤S ∧ relDist S (B x)≤1 := by
        intro x
        by_contra hn
        have hC:=(ht x).resolve_right hn
        exact clique_conflict _ _ _ _ (hcom a b) (hcom a x) (hcom a e) (hcom x e)
          dAB dBA hC.1 hC.2 hn hE.1 hE.2 he (hd x e) (hd e x)
      right
      intro x
      have hsub : (⨆ y,B y)≤S := iSup_le fun y=>(hS y).1
      have fS : relFinite S (B x) := relFinite_sup_left (hf a x) (hf b x)
      exact ⟨relFinite_mono_left hsub fS,(relDist_mono_left hsub fS).trans (hS x).2⟩
  · have hc (x y : X) : B x≤B y ∨ B y≤B x := by
      by_contra hn
      rw [not_or] at hn
      exact hi ⟨x,y,hn⟩
    have hmin : ∃ x,∀ y,B x≤B y := by
      by_cases hh : ∃ a b,B a<B b
      · obtain ⟨a,b,hab⟩:=hh
        refine ⟨a,fun y=>?_⟩
        by_contra hn
        have hya : B y<B a := lt_of_le_of_ne ((hc a y).resolve_left hn) (fun h=>hn h.ge)
        have h1 : relDist (B b) (B a)≠0 := fun h=>hab.not_ge (relDist_zero_le _ _ (hf b a) h)
        have h2 : relDist (B a) (B y)≠0 := fun h=>hya.not_ge (relDist_zero_le _ _ (hf a y) h)
        have h3:=relDist_chain_add hya.le hab.le (hf b y)
        have h4:=hd b y
        omega
      · let a : X := Classical.choice inferInstance
        refine ⟨a,fun y=>?_⟩
        by_contra hn
        exact hh ⟨y,a,lt_of_le_of_ne ((hc a y).resolve_left hn) (fun h=>hn h.ge)⟩
    obtain ⟨a,ha⟩:=hmin
    have he : (⨅ y,B y)=B a := le_antisymm (iInf_le B a) (le_iInf ha)
    left
    intro x
    rw [he]
    exact ⟨hf x a,hd x a⟩

theorem group_multi_orbit_one {G X : Type*} [Group G] [Nonempty X]
    (ρ : G→* (V≃ₗ[K]V)) (B : X→Submodule K V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (ρ g).toLinearMap=B (π g x))
    (hf : ∀ x y,relFinite (B x) (B y)) (hd : ∀ x y,relDist (B x) (B y)≤1) :
    ∃ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧ relDist H (B x)≤1 ∧ relDist (B x) H≤1 := by
  rcases clique_inter_or_sum B hf hd with hI|hS
  · refine ⟨⨅ y,B y,fun g=>?_,fun x=>?_⟩
    · rw [Submodule.map_iInf_of_ker_le (ρ g).surjective (by rw [LinearMap.ker_eq_bot.mpr (ρ g).injective]; exact bot_le)]
      simp_rw [hm]
      apply le_antisymm
      · apply le_iInf
        intro x
        simpa using iInf_le (fun y=>B (π g y)) ((π g).symm x)
      · exact le_iInf fun x=>iInf_le B (π g x)
    · have hh : (⨅ y,B y)≤B x := iInf_le B x
      exact ⟨relFinite_of_le hh,(hI x).1,by rw [relDist_of_le_zero hh]; omega,(hI x).2⟩
  · refine ⟨⨆ y,B y,fun g=>?_,fun x=>?_⟩
    · rw [Submodule.map_iSup]
      simp_rw [hm]
      apply le_antisymm
      · exact iSup_le fun x=>le_iSup B (π g x)
      · apply iSup_le
        intro x
        simpa using le_iSup (fun y=>B (π g y)) ((π g).symm x)
    · have hh : B x≤⨆ y,B y := le_iSup B x
      exact ⟨(hS x).1,relFinite_of_le hh,(hS x).2,by rw [relDist_of_le_zero hh]; omega⟩

end DotExplore.MultiOrbit

end
