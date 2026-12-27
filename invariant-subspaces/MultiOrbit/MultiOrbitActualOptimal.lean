module
public import MultiOrbit.MultiOrbitGameOptimal
public import MultiOrbit.MultiOrbitMinimaxLattice

@[expose] public section

open Module
open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

noncomputable def gameCost (A : Submodule K V) (B : I→Submodule K V) (l : ℝ)
    (i : I) (X : commensLattice A) : ℝ := relCost (B i) X (1-l)

noncomputable def gamePotential (A : Submodule K V) (X : commensLattice A) : ℝ :=
  (relativeHeight A X:ℝ)^2

/-- Exact finite matrix saddle on actual subspaces, secondary maximizer,
and the uniform bound on the positive support of EVERY optimal primal law. -/
theorem actual_finite_optimal
    (A : Submodule K V) (B : I→Submodule K V) (i0 : I) (h0 : B i0=A)
    (k : ℕ) (hk : 1≤k) (hf : ∀ i j,commensurable (B i) (B j))
    (hd : ∀ i j,relDist (B i) (B j)≤k)
    (l : ℝ) (hl : 0<l) (hlo : (k:ℝ)<l*((k:ℝ)^2+1))
    (hhi : l<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)) :
    ∃ (p : I→₀ℝ) (q : (commensLattice A)→₀ℝ) (α β : ℝ),
      IsLaw p ∧ (∀ X,α≤lawExpect (fun i=>gameCost A B l i X) p) ∧
      IsPrimal (gameCost A B l) α q ∧ lawExpect (gamePotential A) q=β ∧
      (∀ r,IsPrimal (gameCost A B l) α r→lawExpect (gamePotential A) r≤β) ∧
      (∀ r,IsPrimal (gameCost A B l) α r→∀ X∈r.support,∀ i,
        relDist (B i) X≤k^2 ∧ relDist (X:Submodule K V) (B i)≤k+1) := by
  classical
  let : Nonempty I:=⟨i0⟩
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hl1 : l<1 := hhi.trans ((div_lt_iff₀ (by positivity : (0:ℝ)<(k:ℝ)^2+k+1)).2 (by nlinarith))
  have hfa (i : I) : commensurable A (B i) := by rw [←h0]; exact hf i0 i
  have hda (i : I) : relDist A (B i)≤k ∧ relDist (B i) A≤k := by rw [←h0]; exact ⟨hd _ _,hd _ _⟩
  obtain ⟨p0,n,H,q0,α,hp0,hnp0,hq0,hnq0,hL,hU⟩:=
    actual_game_finite_saddle A B k hfa hda l hl hl1
  let f:=gameCost A B l
  let v:=gamePotential A
  let p:=finLaw p0
  let q:=(finLaw q0).mapDomain H
  have hp : IsLaw p:=isLaw_finLaw p0 hp0 hnp0
  have hD (X : commensLattice A) : α≤lawExpect (fun i=>f i X) p := by
    rw [expect_finLaw]
    exact hL X
  have hq : IsPrimal f α q := ⟨isLaw_map _ _ (isLaw_finLaw q0 hq0 hnq0),fun i=>by
    rw [expect_map,expect_finLaw]
    exact hU i⟩
  have hb (r : (commensLattice A)→₀ℝ) (hr : IsPrimal f α r)
      (X : commensLattice A) (hX : X∈r.support) (i : I) :
      relDist (B i) X≤k^2 ∧ relDist (X:Submodule K V) (B i)≤k+1 := by
    have hXp : 0<r X := lt_of_le_of_ne (hr.1.1 X) (Ne.symm (Finsupp.mem_support_iff.mp hX))
    have he:=saddle_support_exact f α p r hp hr.1 hD (fun i _=>hr.2 i) X hXp
    let C : Submodule K V:=X
    have hc : commensurable C A:=X.property
    have hCX (i : I) : commensurable C (B i):=commens_trans hc (hfa i)
    have hLoss (Y : commensLattice A) : relLoss B p0 l Y=lawExpect (fun i=>f i Y) p := by
      rw [expect_finLaw]
      unfold relLoss f gameCost relCost
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hnear (Y : Submodule K V) (h1 : relFinite Y C) (h2 : relFinite C Y) :
        relLoss B p0 l C≤relLoss B p0 l Y+0 := by
      let Y' : commensLattice A:=⟨Y,commens_trans ⟨h1,h2⟩ hc⟩
      change relLoss B p0 l X≤relLoss B p0 l Y'+0
      rw [hLoss,hLoss,he,add_zero]
      exact hD Y'
    have hh:=relative_near_directed_bounds B p0 l 0 hp0 hnp0 C (B i) (hCX i)
      (fun j=>⟨(hCX j).2,(hCX j).1⟩) (fun j=>hf j i) k k (fun j=>hd i j) (fun j=>hd j i) hnear
    have hr:=directed_window_round k k k _ _ hk le_rfl le_rfl l 0 hl le_rfl
      (by simpa using hlo) (by simpa using hhi) hh.1 hh.2
    simpa [pow_two] using hr
  let D : Set (commensLattice A):={X|∀ i,relDist (B i) X≤k^2 ∧ relDist (X:Submodule K V) (B i)≤k+1}
  have hfin : ((fun X=>(v X,fun i=>f i X)) '' D).Finite := by
    let Z:=I→(Fin (k^2+1)×Fin (k+2))
    let g (z : Z) : ℝ×(I→ℝ):=
      ((((z i0).2.val:ℝ)-(z i0).1.val)^2,fun i=>l*((z i).1.val:ℝ)+(1-l)*((z i).2.val:ℝ))
    apply (Set.finite_range g).subset
    rintro _ ⟨X,hX,rfl⟩
    let z : Z:=fun i=>(⟨relDist (B i) X,by have hh:=(hX i).1; omega⟩,
      ⟨relDist (X:Submodule K V) (B i),by have hh:=(hX i).2; omega⟩)
    refine ⟨z,Prod.ext ?_ (funext fun i=>?_)⟩
    · unfold g z v gamePotential relativeHeight
      simp only [Int.cast_sub,Int.cast_natCast,h0]
    · unfold g z f gameCost relCost
      ring
  obtain ⟨q1,β,hq1,hV,hmax⟩:=finite_profile_potential_max f v α D q hq hb hfin
  exact ⟨p,q1,α,β,hp,hD,hq1,hV,hmax,hb⟩

end DotExplore.MultiOrbit

end
