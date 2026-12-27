module
public import MultiOrbit.MultiOrbitGameGlobal

@[expose] public section

open Module
open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V T : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Finite test games as actual subspace laws on the common global types. -/
theorem actual_optimal_on
    (A : Submodule K V) (B : T→Submodule K V) (t0 : T) (h0 : B t0=A)
    (k : ℕ) (hk : 1≤k) (hf : ∀ i j,commensurable (B i) (B j))
    (hd : ∀ i j,relDist (B i) (B j)≤k)
    (l : ℝ) (hl : 0<l) (hlo : (k:ℝ)<l*((k:ℝ)^2+1))
    (hhi : l<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1))
    (E : Finset T) (ht0 : t0∈E) :
    ∃ g : OptimalGame (gameCost A B l) (gamePotential A) E,
      ∀ r,PrimalOn (gameCost A B l) E g.α r→∀ X∈r.support,∀ t∈E,
        relDist (B t) X≤k^2 ∧ relDist (X:Submodule K V) (B t)≤k+1 := by
  classical
  let B' (t : E):=B t
  let i0 : E:=⟨t0,ht0⟩
  obtain ⟨p,q,α,β,hp,hD,hq,hV,hmax,hbound⟩:=actual_finite_optimal A B' i0 h0 k hk
    (fun i j=>hf i j) (fun i j=>hd i j) l hl hlo hhi
  let p':=p.mapDomain (Subtype.val : E→T)
  have hd' : DualOn (gameCost A B l) E α p' := by
    refine ⟨isLaw_map _ _ hp,?_,fun X=>?_⟩
    · intro t ht
      have hsub:=Finsupp.mapDomain_support (f:=(Subtype.val : E→T)) (s:=p)
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (hsub ht)
      exact i.property
    · rw [expect_map]
      exact hD X
  let g : OptimalGame (gameCost A B l) (gamePotential A) E:=
    { p:=p',q:=q,α:=α,β:=β,dual:=hd',
      primal:=⟨hq.1,fun t ht=>hq.2 ⟨t,ht⟩⟩,
      potential:=hV,
      optimal:=fun r hr=>hmax r ⟨hr.1,fun i=>hr.2 i i.property⟩ }
  exact ⟨g,fun r hr X hX t ht=>hbound r ⟨hr.1,fun i=>hr.2 i i.property⟩ X hX ⟨t,ht⟩⟩

/-- The actual finite-profile stabilization yields a global exact saddle
law on arbitrary vector spaces and arbitrary test families. -/
theorem actual_global_optimal
    (A : Submodule K V) (B : T→Submodule K V) (t0 : T) (h0 : B t0=A)
    (k : ℕ) (hk : 1≤k) (hf : ∀ i j,commensurable (B i) (B j))
    (hd : ∀ i j,relDist (B i) (B j)≤k)
    (l : ℝ) (hl : 0<l) (hlo : (k:ℝ)<l*((k:ℝ)^2+1))
    (hhi : l<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)) :
    ∃ (p : T→₀ℝ) (q : (commensLattice A)→₀ℝ) (α β : ℝ),
      IsLaw p ∧ (∀ X,α≤lawExpect (fun t=>gameCost A B l t X) p) ∧
      IsPrimal (gameCost A B l) α q ∧ lawExpect (gamePotential A) q=β ∧
      (∀ r,IsPrimal (gameCost A B l) α r→lawExpect (gamePotential A) r≤β) := by
  classical
  let S:=↥(commensLattice A)
  let A' : S:=⟨A,relFinite_of_le le_rfl,relFinite_of_le le_rfl⟩
  let : Nonempty S:=⟨A'⟩
  let f:=gameCost A B l
  let v:=gamePotential A
  have hex (E : Finset T):=actual_optimal_on A B t0 h0 k hk hf hd l hl hlo hhi
    (insert t0 E) (Finset.mem_insert_self _ _)
  choose g hg using hex
  let Z:=↥(Finset.Icc (-(k:ℤ)^2) ((k:ℤ)+1))
  let z0 : Z:=⟨0,Finset.mem_Icc.mpr ⟨by nlinarith [sq_nonneg (k:ℤ)],by positivity⟩⟩
  let key (X : S) : Z:=if hh : relativeHeight A X∈Finset.Icc (-(k:ℤ)^2) ((k:ℤ)+1)
    then ⟨relativeHeight A X,hh⟩ else z0
  let R:=Fin (k^2+1)×Fin (k+2)
  let value (r : R):=l*(r.1.val:ℝ)+(1-l)*(r.2.val:ℝ)
  let pot (z : Z):=((z.val:ℤ):ℝ)^2
  have hkey (E : Finset T) (r : S→₀ℝ) (hr : PrimalOn f (insert t0 E) (g E).α r)
      (X : S) (hX : X∈r.support) : (key X).val=relativeHeight A X := by
    have hh:=hg E r hr X hX t0 (Finset.mem_insert_self _ _)
    rw [h0] at hh
    have hn : relativeHeight A X∈Finset.Icc (-(k:ℤ)^2) ((k:ℤ)+1) := by
      rw [Finset.mem_Icc]
      unfold relativeHeight
      have h1 : (relDist A X:ℤ)≤(k:ℤ)^2 := by exact_mod_cast hh.1
      omega
    unfold key
    rw [dite_eq_left hn]
  have hu (E : Finset T) (r s : S→₀ℝ) (hr : PrimalOn f (insert t0 E) (g E).α r)
      (hs : PrimalOn f (insert t0 E) (g E).α s)
      (hvr : lawExpect v r=(g E).β) (hvs : lawExpect v s=(g E).β)
      (x y : S) (hx : 0<r x) (hy : 0<s y) (he : key x=key y) : x=y := by
    let B' (t : ↥(insert t0 E)):=B t
    have hc (t : ↥(insert t0 E)) : commensurable (B' t) A:=by rw [←h0]; exact hf t t0
    have hcmp:=actual_optimal_supports_comparable A B' hc l (g E).α (g E).β r s
      ⟨hr.1,fun t=>hr.2 t t.property⟩ ⟨hs.1,fun t=>hs.2 t t.property⟩ hvr hvs
      (fun p hp=>(g E).optimal p ⟨hp.1,fun t ht=>hp.2 ⟨t,ht⟩⟩) x y hx hy
    have hh : relativeHeight A x=relativeHeight A y := by
      rw [←hkey E r hr x (Finsupp.mem_support_iff.mpr hx.ne'),
        ←hkey E s hs y (Finsupp.mem_support_iff.mpr hy.ne'),he]
    have hxa : commensurable (x:Submodule K V) A:=x.property
    have hya : commensurable (y:Submodule K V) A:=y.property
    have hxy:=commens_trans hxa ⟨hya.2,hya.1⟩
    rcases hcmp with hxy'|hyx'
    · by_contra hn
      have hlt : (x:Submodule K V)<(y:Submodule K V) := lt_of_le_of_ne hxy' (fun h=>hn (Subtype.ext h))
      exact (relativeHeight_strict A x y ⟨hxa.2,hxa.1⟩ ⟨hya.2,hya.1⟩ hxy hlt).ne hh
    · by_contra hn
      have hlt : (y:Submodule K V)<(x:Submodule K V) := lt_of_le_of_ne hyx' (fun h=>hn (Subtype.ext h.symm))
      exact (relativeHeight_strict A y x ⟨hya.2,hya.1⟩ ⟨hxa.2,hxa.1⟩ ⟨hxy.2,hxy.1⟩ hlt).ne hh.symm
  have hinj (E : Finset T) : Set.InjOn key (↑(g E).q.support) := by
    intro x hx y hy he
    exact hu E (g E).q (g E).q (g E).primal (g E).primal (g E).potential (g E).potential x y
      (lt_of_le_of_ne ((g E).primal.1.1 x) (Ne.symm (Finsupp.mem_support_iff.mp hx)))
      (lt_of_le_of_ne ((g E).primal.1.1 y) (Ne.symm (Finsupp.mem_support_iff.mp hy))) he
  have hpay (E : Finset T) (t : T) (ht : t∈insert t0 E) (X : S) (hX : X∈(g E).q.support) :
      ∃ r : R,value r=f t X := by
    obtain ⟨h1,h2⟩:=hg E (g E).q (g E).primal X hX t ht
    refine ⟨(⟨relDist (B t) X,by omega⟩,⟨relDist (X:Submodule K V) (B t),by omega⟩),?_⟩
    unfold value f gameCost relCost
    ring
  have hpot (E : Finset T) (X : S) (hX : X∈(g E).q.support) : v X=pot (key X) := by
    unfold v gamePotential pot
    rw [hkey E (g E).q (g E).primal X hX]
  have hfin:=finite_coded_game_values f v (fun E=>insert t0 E) g key value pot hinj hpay hpot
  obtain ⟨p,q,α,β,hp,hD,hq,hV,hmax,_⟩:=global_game_of_finite_values f v t0 g key hfin hu
  exact ⟨p,q,α,β,hp,hD,hq,hV,hmax⟩

end DotExplore.MultiOrbit

end
