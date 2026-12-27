module
public import SingleOrbit.SingleOrbitNearActual

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem relDist_of_le_zero {A B : Submodule K V} (h : A≤B) : relDist A B=0 := by
  have he : A.map B.mkQ=⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.map_le_iff_le_comap.mpr
    change A≤LinearMap.ker B.mkQ
    rwa [Submodule.ker_mkQ]
  unfold relDist
  rw [he,finrank_bot]

theorem commens_sup_left {A B : Submodule K V} (h : commensurable A B) : commensurable (A⊔B) A :=
  ⟨relFinite_sup_left (relFinite_of_le le_rfl) h.2,relFinite_of_le le_sup_left⟩

theorem commens_inf_left {A B : Submodule K V} (h : commensurable A B) : commensurable (A⊓B) A :=
  ⟨relFinite_of_le inf_le_left,relFinite_pair_inf (relFinite_of_le le_rfl) h.1⟩

theorem relDist_sup_base (A B : Submodule K V) : relDist (A⊔B) A=relDist B A := by
  unfold relDist
  rw [Submodule.map_sup,Submodule.mkQ_map_self,bot_sup_eq]

theorem relDist_inf_base (A B : Submodule K V) : relDist A (A⊓B)=relDist A B := by
  rw [relDist_quot,relDist_quot]
  have he : (A⊓B).comap A.subtype=B.comap A.subtype := by
    rw [Submodule.comap_inf]
    have hh : A.comap A.subtype=⊤ := by
      apply top_unique
      intro x _
      exact x.property
    rw [hh,top_inf_eq]
  rw [he]

theorem relDist_sup_subadd (A B C : Submodule K V)
    (hA : relFinite A C) (hB : relFinite B C) :
    relDist (A⊔B) C≤relDist A C+relDist B C := by
  unfold relFinite at hA hB
  unfold relDist
  rw [Submodule.map_sup]
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq (A.map C.mkQ) (B.map C.mkQ)
  omega

/-- Exact relative-distance difference for a downward comparison, with
no hypothesis of finite-dimensional ambient space. -/
theorem relDist_inf_difference (B H A : Submodule K V)
    (hBH : commensurable B H) (hBA : commensurable B A) (hHA : commensurable H A) :
    relDist B (H⊓A)=relDist B H+relDist (B⊓H) A := by
  let C:=B⊓H⊓A
  obtain ⟨hB,hH,hA⟩:=common_triple B H A hBH hBA hHA
  have hCB : C≤B := inf_le_left.trans inf_le_left
  have hCH : C≤H := inf_le_left.trans inf_le_right
  have hCA : C≤A := inf_le_right
  have hCI : C≤H⊓A := le_inf hCH hCA
  have h1:=localRank_distance C B (H⊓A) hCI hB
  have h2:=localRank_distance C B H hCH hB
  have h3:=localRank_distance C (B⊓H) A hCA (relFinite_mono_left inf_le_left hB)
  rw [inf_assoc] at h3
  omega

/-- Relative upward comparison at one actual member. The inequality uses
the distance from target A to member B (the original ordered direction). -/
theorem relative_cost_sup_bound (B H A : Submodule K V) (t : ℝ)
    (hBH : commensurable B H) (hBA : commensurable B A) (hHA : commensurable H A) :
    relCost B (H⊔A) t-relCost B H t≤(relDist A B:ℝ)-(1-t)*(relDist A H:ℝ) := by
  let S:=H⊔A
  have hSH : commensurable S H := commens_sup_left hHA
  have hBS : commensurable B S := commens_trans hBH ⟨hSH.2,hSH.1⟩
  have hdiff := relativeHeight_diff B S H hBS hBH hSH
  unfold relativeHeight at hdiff
  have hzero : relDist H S=0 := relDist_of_le_zero le_sup_left
  have hsum : relDist S H=relDist A H := relDist_sup_base H A
  rw [hzero,hsum] at hdiff
  have hh : (relDist S B:ℝ)-(relDist B S:ℝ)-((relDist H B:ℝ)-(relDist B H:ℝ))=
      (relDist A H:ℝ) := by
    have he := congrArg (fun x : ℤ=>(x:ℝ)) hdiff
    push_cast at he
    simpa using he
  have hb : relDist S B≤relDist H B+relDist A B := relDist_sup_subadd H A B hBH.2 hBA.2
  have hbR : (relDist S B:ℝ)≤(relDist H B:ℝ)+relDist A B := by exact_mod_cast hb
  have hhm:=congrArg (fun x:ℝ=>t*x) hh
  change relCost B S t-relCost B H t≤_
  unfold relCost
  nlinarith

/-- Relative downward comparison, with the reverse ordered direction. -/
theorem relative_cost_inf_bound (B H A : Submodule K V) (t : ℝ)
    (hBH : commensurable B H) (hBA : commensurable B A) (hHA : commensurable H A) :
    relCost B (H⊓A) t-relCost B H t≤(relDist B A:ℝ)-t*(relDist H A:ℝ) := by
  let S:=H⊓A
  have hSH : commensurable S H := commens_inf_left hHA
  have hBS : commensurable B S := commens_trans hBH ⟨hSH.2,hSH.1⟩
  have hdiff:=relativeHeight_diff B S H hBS hBH hSH
  unfold relativeHeight at hdiff
  have hzero : relDist S H=0 := relDist_of_le_zero inf_le_left
  have hbase : relDist H S=relDist H A := relDist_inf_base H A
  rw [hzero,hbase] at hdiff
  have hh : (relDist S B:ℝ)-(relDist B S:ℝ)-((relDist H B:ℝ)-(relDist B H:ℝ))=
      -(relDist H A:ℝ) := by
    have he := congrArg (fun x : ℤ=>(x:ℝ)) hdiff
    push_cast at he
    simpa using he
  have hdiff2 : relDist B S=relDist B H+relDist (B⊓H) A := relDist_inf_difference B H A hBH hBA hHA
  have hd := relDist_mono_left (A:=B⊓H) (A':=B) (B:=A) inf_le_left hBA.1
  have hb : (relDist B S:ℝ)≤(relDist B H:ℝ)+relDist B A := by
    exact_mod_cast (show relDist B S≤relDist B H+relDist B A by omega)
  have hhm:=congrArg (fun x:ℝ=>t*x) hh
  change relCost B S t-relCost B H t≤_
  unfold relCost
  nlinarith

variable [Fintype I]

/-- Both first-order comparisons for the same actual near certificate,
without imposing equality of the relative ranks of the target and the
support. The separate ordered cross bounds can be different. -/
theorem relative_near_directed_bounds (B : I→Submodule K V) (p : I→ℝ) (l ε : ℝ)
    (hp : ∀ i,0≤p i) (hnorm : ∑ i,p i=1)
    (H A : Submodule K V) (hHA : commensurable H A)
    (hBH : ∀ i,commensurable (B i) H) (hBA : ∀ i,commensurable (B i) A)
    (m n : ℕ) (hup : ∀ i,relDist A (B i)≤m) (hdown : ∀ i,relDist (B i) A≤n)
    (hnear : ∀ S : Submodule K V,relFinite S H→ relFinite H S→
      relLoss B p l H≤relLoss B p l S+ε) :
    l*(relDist A H:ℝ)≤(m:ℝ)+ε ∧ (1-l)*(relDist H A:ℝ)≤(n:ℝ)+ε := by
  let f (S : Submodule K V) := ∑ i,p i*relCost (B i) S (1-l)
  have hf (S : Submodule K V) : f S=relLoss B p l S := by
    unfold f relLoss relCost
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · have hs := commens_sup_left hHA
    have h1 := hnear (H⊔A) hs.1 hs.2
    rw [←hf,←hf] at h1
    have hsum : f (H⊔A)-f H≤(m:ℝ)-l*(relDist A H:ℝ) := by
      unfold f
      rw [←Finset.sum_sub_distrib]
      simp_rw [←mul_sub]
      calc
        _≤∑ i,p i*((m:ℝ)-l*(relDist A H:ℝ)) := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hp i)
          have hc:=relative_cost_sup_bound (B i) H A (1-l) (hBH i) (hBA i) hHA
          have hm : (relDist A (B i):ℝ)≤m := by exact_mod_cast hup i
          ring_nf at hc
          linarith
        _=_ := by rw [←Finset.sum_mul,hnorm,one_mul]
    linarith
  · have hs := commens_inf_left hHA
    have h1 := hnear (H⊓A) hs.1 hs.2
    rw [←hf,←hf] at h1
    have hsum : f (H⊓A)-f H≤(n:ℝ)-(1-l)*(relDist H A:ℝ) := by
      unfold f
      rw [←Finset.sum_sub_distrib]
      simp_rw [←mul_sub]
      calc
        _≤∑ i,p i*((n:ℝ)-(1-l)*(relDist H A:ℝ)) := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hp i)
          have hc:=relative_cost_inf_bound (B i) H A (1-l) (hBH i) (hBA i) hHA
          have hn : (relDist (B i) A:ℝ)≤n := by exact_mod_cast hdown i
          linarith
        _=_ := by rw [←Finset.sum_mul,hnorm,one_mul]
    linarith

end DotExplore.MultiOrbit

end
