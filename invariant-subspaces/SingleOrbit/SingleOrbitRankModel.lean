module
public import SingleOrbit.SingleOrbitCommens

@[expose] public section

open Module
namespace DotExplore.SingleOrbit
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Rank-nullity needs only the first subspace to have finite dimension. -/
theorem relDist_rank_add (A B : Submodule K V) [FiniteDimensional K A] :
    relDist A B+finrank K (A⊓B : Submodule K V)=finrank K A := by
  let L:=B.mkQ.domRestrict A
  have hrange : LinearMap.range L=A.map B.mkQ := LinearMap.range_domRestrict A B.mkQ
  have hker : (LinearMap.ker L).map A.subtype=A⊓B := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,(Submodule.Quotient.mk_eq_zero B).mp hw⟩
    · rintro ⟨hw,hB⟩
      exact ⟨⟨v,hw⟩,(Submodule.Quotient.mk_eq_zero B).mpr hB,rfl⟩
  have hh:=LinearMap.finrank_range_add_finrank_ker L
  unfold relDist
  rw [hrange,←hker,Submodule.finrank_map_subtype_eq] at *
  exact hh

noncomputable def localRank (C X : Submodule K V) : ℕ := finrank K (X.map C.mkQ)

theorem map_inf_quot (C X Y : Submodule K V) (hCY : C≤Y) :
    (X⊓Y).map C.mkQ=X.map C.mkQ⊓Y.map C.mkQ := by
  rw [Submodule.map_inf_eq_map_inf_comap,Submodule.comap_map_eq,Submodule.ker_mkQ,sup_eq_left.mpr hCY]

theorem localRank_distance (C X Y : Submodule K V) (hCY : C≤Y)
    (hf : relFinite X C) : relDist X Y+localRank C (X⊓Y)=localRank C X := by
  have h1:=relDist_map C.mkQ X Y (by rw [Submodule.ker_mkQ]; exact hCY)
  have h2 : FiniteDimensional K (X.map C.mkQ) := hf
  have hh:=relDist_rank_add (X.map C.mkQ) (Y.map C.mkQ)
  rw [h1,←map_inf_quot C X Y hCY] at hh
  exact hh

theorem localRank_modular (C X Y : Submodule K V) (hCY : C≤Y)
    (hx : relFinite X C) (hy : relFinite Y C) :
    localRank C (X⊔Y)+localRank C (X⊓Y)=localRank C X+localRank C Y := by
  unfold relFinite at hx hy
  unfold localRank
  rw [Submodule.map_sup,map_inf_quot C X Y hCY]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

theorem localRank_mono (C : Submodule K V) {X Y : Submodule K V}
    (h : X≤Y) (hy : relFinite Y C) : localRank C X≤localRank C Y := by
  unfold relFinite at hy
  exact Submodule.finrank_mono (Submodule.map_mono h)

theorem localRank_strict (C : Submodule K V) {X Y : Submodule K V}
    (h : X<Y) (hCX : C≤X) (hy : relFinite Y C) : localRank C X<localRank C Y := by
  unfold relFinite at hy
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne (Submodule.map_mono h.le)
  intro he
  have hh:=congrArg (Submodule.comap C.mkQ) he
  rw [Submodule.comap_map_eq,Submodule.comap_map_eq,Submodule.ker_mkQ,sup_eq_left.mpr hCX,
    sup_eq_left.mpr (hCX.trans h.le)] at hh
  exact h.ne hh

/-- Common finite quotient for a commensurable triple. -/
theorem common_triple (A B C : Submodule K V)
    (hab : commensurable A B) (hac : commensurable A C) (hbc : commensurable B C) :
    let D:=A⊓B⊓C
    relFinite A D ∧ relFinite B D ∧ relFinite C D := by
  dsimp only
  exact ⟨relFinite_pair_inf (relFinite_pair_inf (relFinite_of_le le_rfl) hab.1) hac.1,
    relFinite_pair_inf (relFinite_pair_inf hab.2 (relFinite_of_le le_rfl)) hbc.1,
    relFinite_pair_inf (relFinite_pair_inf hac.2 hbc.2) (relFinite_of_le le_rfl)⟩

noncomputable def relativeHeight (A X : Submodule K V) : ℤ :=
  (relDist X A:ℤ)-(relDist A X:ℤ)

theorem relativeHeight_diff (A X Y : Submodule K V)
    (hax : commensurable A X) (hay : commensurable A Y) (hxy : commensurable X Y) :
    relativeHeight A X-relativeHeight A Y=(relDist X Y:ℤ)-(relDist Y X:ℤ) := by
  let C:=A⊓X⊓Y
  obtain ⟨hA,hX,hY⟩ := common_triple A X Y hax hay hxy
  have hCA : C≤A := inf_le_left.trans inf_le_left
  have hCX : C≤X := inf_le_left.trans inf_le_right
  have hCY : C≤Y := inf_le_right
  have h1:=localRank_distance C X A hCA hX
  have h2:=localRank_distance C A X hCX hA
  have h3:=localRank_distance C Y A hCA hY
  have h4:=localRank_distance C A Y hCY hA
  have h5:=localRank_distance C X Y hCY hX
  have h6:=localRank_distance C Y X hCX hY
  rw [inf_comm A X] at h2
  rw [inf_comm A Y] at h4
  rw [inf_comm Y X] at h6
  unfold relativeHeight
  omega

theorem relativeHeight_strict (A X Y : Submodule K V)
    (hax : commensurable A X) (hay : commensurable A Y) (hxy : commensurable X Y)
    (h : X<Y) : relativeHeight A X<relativeHeight A Y := by
  have hh:=relativeHeight_diff A Y X hay hax ⟨hxy.2,hxy.1⟩
  have hzero : relDist X Y=0 := by
    unfold relDist
    have he : X.map Y.mkQ=⊥ := by
      apply le_antisymm _ bot_le
      apply Submodule.map_le_iff_le_comap.mpr
      change X≤LinearMap.ker Y.mkQ
      rw [Submodule.ker_mkQ]; exact h.le
    rw [he]
    simp
  have hn : relDist Y X≠0 := fun he=>h.not_ge (relDist_zero_le Y X hxy.2 he)
  omega

/-- The actual pairwise weighted directed loss is submodular on the
commensurability class. -/
theorem relative_cost_sub (B X Y : Submodule K V) (t : ℝ)
    (hbx : commensurable B X) (hby : commensurable B Y) (hxy : commensurable X Y) :
    (1-t)*(relDist B (X⊓Y):ℝ)+t*(relDist (X⊓Y) B:ℝ)+
      ((1-t)*(relDist B (X⊔Y):ℝ)+t*(relDist (X⊔Y) B:ℝ))≤
    (1-t)*(relDist B X:ℝ)+t*(relDist X B:ℝ)+
      ((1-t)*(relDist B Y:ℝ)+t*(relDist Y B:ℝ)) := by
  let C:=B⊓X⊓Y
  obtain ⟨hB,hX,hY⟩:=common_triple B X Y hbx hby hxy
  have hCB : C≤B:=inf_le_left.trans inf_le_left
  have hCX : C≤X:=inf_le_left.trans inf_le_right
  have hCY : C≤Y:=inf_le_right
  have hCI : C≤X⊓Y:=le_inf hCX hCY
  have hCS : C≤X⊔Y:=hCX.trans le_sup_left
  have hI:=relFinite_mono_left (A:=X⊓Y) inf_le_left hX
  have hS:=relFinite_sup_left hX hY
  have h1:=localRank_distance C B (X⊓Y) hCI hB
  have h2:=localRank_distance C (X⊓Y) B hCB hI
  have h3:=localRank_distance C B (X⊔Y) hCS hB
  have h4:=localRank_distance C (X⊔Y) B hCB hS
  have h5:=localRank_distance C B X hCX hB
  have h6:=localRank_distance C X B hCB hX
  have h7:=localRank_distance C B Y hCY hB
  have h8:=localRank_distance C Y B hCB hY
  rw [inf_comm (X⊓Y) B] at h2
  rw [inf_comm (X⊔Y) B] at h4
  rw [inf_comm X B] at h6
  rw [inf_comm Y B] at h8
  have hm:=localRank_modular C X Y hCY hX hY
  have hmod:=localRank_modular C (B⊓X) (B⊓Y) (le_inf hCB hCY)
    (relFinite_mono_left inf_le_left hB) (relFinite_mono_left inf_le_left hB)
  have hjoin:=localRank_mono C
    (show (B⊓X)⊔(B⊓Y)≤B⊓(X⊔Y) from sup_le
      (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
    (relFinite_mono_left inf_le_left hB)
  rw [show (B⊓X)⊓(B⊓Y)=B⊓(X⊓Y) by ac_rfl] at hmod
  have hmain : localRank C (B⊓X)+localRank C (B⊓Y)≤
      localRank C (B⊓(X⊓Y))+localRank C (B⊓(X⊔Y)) := by omega
  have hd1 : (relDist B (X⊓Y):ℝ)+(localRank C (B⊓(X⊓Y)):ℝ)=localRank C B := by exact_mod_cast h1
  have hd2 : (relDist (X⊓Y) B:ℝ)+(localRank C (B⊓(X⊓Y)):ℝ)=localRank C (X⊓Y) := by exact_mod_cast h2
  have hd3 : (relDist B (X⊔Y):ℝ)+(localRank C (B⊓(X⊔Y)):ℝ)=localRank C B := by exact_mod_cast h3
  have hd4 : (relDist (X⊔Y) B:ℝ)+(localRank C (B⊓(X⊔Y)):ℝ)=localRank C (X⊔Y) := by exact_mod_cast h4
  have hd5 : (relDist B X:ℝ)+(localRank C (B⊓X):ℝ)=localRank C B := by exact_mod_cast h5
  have hd6 : (relDist X B:ℝ)+(localRank C (B⊓X):ℝ)=localRank C X := by exact_mod_cast h6
  have hd7 : (relDist B Y:ℝ)+(localRank C (B⊓Y):ℝ)=localRank C B := by exact_mod_cast h7
  have hd8 : (relDist Y B:ℝ)+(localRank C (B⊓Y):ℝ)=localRank C Y := by exact_mod_cast h8
  have hmR : (localRank C (X⊔Y):ℝ)+(localRank C (X⊓Y):ℝ)=localRank C X+localRank C Y := by exact_mod_cast hm
  have hmainR : (localRank C (B⊓X):ℝ)+(localRank C (B⊓Y):ℝ)≤
      localRank C (B⊓(X⊓Y))+localRank C (B⊓(X⊔Y)) := by exact_mod_cast hmain
  have hmul:=congrArg (fun x:ℝ=>t*x) hmR
  have hmul1:=congrArg (fun x:ℝ=>t*x) hd1
  have hmul2:=congrArg (fun x:ℝ=>t*x) hd2
  have hmul3:=congrArg (fun x:ℝ=>t*x) hd3
  have hmul4:=congrArg (fun x:ℝ=>t*x) hd4
  have hmul5:=congrArg (fun x:ℝ=>t*x) hd5
  have hmul6:=congrArg (fun x:ℝ=>t*x) hd6
  have hmul7:=congrArg (fun x:ℝ=>t*x) hd7
  have hmul8:=congrArg (fun x:ℝ=>t*x) hd8
  nlinarith

end DotExplore.SingleOrbit

end
