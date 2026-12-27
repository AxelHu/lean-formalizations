module
public import MultiOrbit.ActualFiniteWitness

@[expose] public section

open Module
open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V G X : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G] [Nonempty X]

/-- Full asymmetric quadratic bound for an arbitrary invariant family.
No ambient, orbit, transitivity, or irreducibility assumption. -/
theorem group_multi_orbit_quadratic
    (ρ : G→* (V≃ₗ[K]V)) (B : X→Submodule K V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (ρ g).toLinearMap=B (π g x))
    (k : ℕ) (hf : ∀ x y,relFinite (B x) (B y)) (hd : ∀ x y,relDist (B x) (B y)≤k) :
    ∃ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧ relDist H (B x)≤k ∧ relDist (B x) H≤k^2 := by
  classical
  let a : X:=Classical.choice inferInstance
  by_cases hk0 : k=0
  · subst k
    have he (x : X):B x=B a := le_antisymm
      (relDist_zero_le _ _ (hf x a) (by have :=hd x a; omega))
      (relDist_zero_le _ _ (hf a x) (by have :=hd a x; omega))
    exact ⟨B a,fun g=>(hm g a).trans (he _),fun x=>⟨hf a x,hf x a,hd a x,by simpa using hd x a⟩⟩
  have hk : 1≤k := by omega
  have hcom (x y : X) : commensurable (B x) (B y):=⟨hf x y,hf y x⟩
  let h (x : X):=relativeHeight (B a) (B x)
  have hh (x : X) : h x∈Finset.Icc (-(k:ℤ)) (k:ℤ) := by
    rw [Finset.mem_Icc]
    unfold h relativeHeight
    have h1:=hd a x
    have h2:=hd x a
    omega
  have hfin : (Set.range h).Finite := (Finset.finite_toSet _).subset (by rintro _ ⟨x,rfl⟩; exact hh x)
  obtain ⟨m,hm',hmmin⟩:=hfin.exists_minimal ⟨h a,⟨a,rfl⟩⟩
  obtain ⟨x0,rfl⟩:=hm'
  have hmin (x : X) : h x0≤h x := by
    by_contra! hn
    exact (not_le_of_gt hn) (hmmin ⟨x,rfl⟩ hn.le)
  let A:=B x0
  have hA (x : X) : 0≤relativeHeight A (B x) := by
    have h1:=relativeHeight_diff (B a) (B x) (B x0) (hcom a x) (hcom a x0) (hcom x x0)
    have h2:=hmin x
    unfold h at h2
    unfold A relativeHeight
    omega
  let T:= {x : X // relativeHeight A (B x)=0}
  let t0 : T:=⟨x0,by simp [A,relativeHeight]⟩
  let B' (t : T):=B t
  have hc (g : G) : commensurable A (A.map (ρ g).toLinearMap) := by
    change commensurable (B x0) ((B x0).map (ρ g).toLinearMap)
    rw [hm]
    exact hcom _ _
  have hdc (g : G) : relDist A (A.map (ρ g).toLinearMap)≤k ∧
      relDist (A.map (ρ g).toLinearMap) A≤k := by
    change relDist (B x0) ((B x0).map (ρ g).toLinearMap)≤k ∧ relDist ((B x0).map (ρ g).toLinearMap) (B x0)≤k
    rw [hm]
    exact ⟨hd _ _,hd _ _⟩
  have hheight (g : G) (Y : Submodule K V) (hY : commensurable A Y) :
      relativeHeight A (Y.map (ρ g).toLinearMap)=relativeHeight A Y :=
    bounded_height_invariant ρ A k hc hdc Y hY g
  have hall (x : X) (g : G) : relativeHeight A (B (π g x))=relativeHeight A (B x) := by
    rw [←hm]
    exact hheight g _ (hcom x0 x)
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  let lo : ℝ:=(k:ℝ)/((k:ℝ)^2+1)
  let hi : ℝ:=((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)
  have hlhi : lo<hi := by
    unfold lo hi
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    ring_nf
    norm_num
  let l:=(lo+hi)/2
  have hlo : (k:ℝ)<l*((k:ℝ)^2+1) := (div_lt_iff₀ (by positivity)).mp (show lo<l by unfold l; linarith)
  have hhi : l<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1) := by change l<hi; unfold l; linarith
  have hl : 0<l := by
    have hlo' : 0<lo := by unfold lo; positivity
    unfold l
    linarith
  obtain ⟨p,q,α,β,hp,hD,hq,hV,hmax⟩:=actual_global_optimal_finite_witness A B' t0 rfl k hk
    (fun i j=>hcom i j) (fun i j=>hd i j) l hl hlo hhi
  let S:=↥(commensLattice A)
  let f:=gameCost A B' l
  let v:=gamePotential A
  have hgt (g : G) (Y : S) : commensurable (Y.val.map (ρ g).toLinearMap) A := by
    have hY : commensurable Y.val A:=Y.property
    have hh : commensurable (Y.val.map (ρ g).toLinearMap) (A.map (ρ g).toLinearMap) := by
      constructor
      · exact (relFinite_map _ _ _ (by rw [LinearMap.ker_eq_bot.mpr (ρ g).injective]; exact bot_le)).mpr hY.1
      · exact (relFinite_map _ _ _ (by rw [LinearMap.ker_eq_bot.mpr (ρ g).injective]; exact bot_le)).mpr hY.2
    exact commens_trans hh ⟨(hc g).2,(hc g).1⟩
  let move (g : G) (Y : S):S:=⟨Y.val.map (ρ g).toLinearMap,hgt g Y⟩
  have hmove (g : G) : Function.Injective (move g) := by
    intro Y Z he
    apply Subtype.ext
    exact Submodule.map_injective_of_injective (ρ g).injective (congrArg Subtype.val he)
  have hmovheight (g : G) (Y : S) : relativeHeight A (move g Y)=relativeHeight A Y :=
    hheight g Y ⟨Y.property.2,Y.property.1⟩
  have hinv (Y : S) (hY : 0<q Y) (g : G) : (move g Y : S)=Y := by
    let r:=q.mapDomain (move g)
    have hr : IsPrimal f α r := by
      refine ⟨isLaw_map _ _ hq.1,fun t=>?_⟩
      let u : T:=⟨π g⁻¹ t,by rw [hall]; exact t.property⟩
      have hBu : (B' u).map (ρ g).toLinearMap=B' t := by
        change (B (π g⁻¹ t)).map (ρ g).toLinearMap=B t
        rw [←hm,←Submodule.map_comp,←show (ρ (g*g⁻¹)).toLinearMap=
          (ρ g).toLinearMap.comp (ρ g⁻¹).toLinearMap by rw [map_mul]; rfl,mul_inv_cancel,map_one]
        simp
      rw [expect_map]
      have he : (f t∘move g)=f u := by
        funext Z
        unfold f gameCost relCost
        change (1-(1-l))*(relDist (B' t) ((Z:Submodule K V).map (ρ g).toLinearMap):ℝ)+
          (1-l)*(relDist ((Z:Submodule K V).map (ρ g).toLinearMap) (B' t):ℝ)=_
        rw [←hBu,relDist_equiv_map,relDist_equiv_map]
      rw [he]
      exact hq.2 u
    have hrV : lawExpect v r=β := by
      rw [expect_map,←hV]
      apply expect_eq_on_support
      intro Z _
      unfold v gamePotential
      change (relativeHeight A (move g Z):ℝ)^2=(relativeHeight A Z:ℝ)^2
      rw [hmovheight]
    have hp' : 0<r (move g Y) := by
      unfold r
      rwa [Finsupp.mapDomain_apply_of_injective (hmove g)]
    have hcmp:=actual_optimal_supports_comparable A B' (fun t=>hcom t x0) l α β r q hr hq hrV hV hmax
      (move g Y) Y hp' hY
    have he:=hmovheight g Y
    have hY1 : commensurable (Y:Submodule K V) A:=Y.property
    have hY2 : commensurable (move g Y:Submodule K V) A:=(move g Y).property
    have hYY:=commens_trans hY2 ⟨hY1.2,hY1.1⟩
    rcases hcmp with h1|h2
    · by_contra hn
      have hlt : (move g Y:Submodule K V)<(Y:Submodule K V) := lt_of_le_of_ne h1 (fun h=>hn (Subtype.ext h))
      exact (relativeHeight_strict A _ _ ⟨hY2.2,hY2.1⟩ ⟨hY1.2,hY1.1⟩ hYY hlt).ne he
    · by_contra hn
      have hlt : (Y:Submodule K V)<(move g Y:Submodule K V) := lt_of_le_of_ne h2 (fun h=>hn (Subtype.ext h.symm))
      exact (relativeHeight_strict A _ _ ⟨hY1.2,hY1.1⟩ ⟨hY2.2,hY2.1⟩ ⟨hYY.2,hYY.1⟩ hlt).ne he.symm
  obtain ⟨H0,hH0,hminH⟩:=q.support.exists_minimal (law_support_nonempty q hq.1)
  have hpos (Y : S) (hY : Y∈q.support) : 0<q Y :=
    lt_of_le_of_ne (hq.1.1 Y) (Ne.symm (Finsupp.mem_support_iff.mp hY))
  have hleast (Y : S) (hY : Y∈q.support) : H0≤Y := by
    rcases actual_optimal_supports_comparable A B' (fun t=>hcom t x0) l α β q q hq hq hV hV hmax
      H0 Y (hpos H0 hH0) (hpos Y hY) with hh|hh
    · exact hh
    · exact hminH hY hh
  let I:=↥p.support
  let J:=↥q.support
  let j0 : J:=⟨H0,hH0⟩
  let s (i : I) : X:=i.val.val
  let H (j : J) : Submodule K V:=j.val.val
  let p' (i : I):=p i
  let q' (j : J):=q j
  have hp' (i : I) : 0<p' i := lt_of_le_of_ne (hp.1 i) (Ne.symm (Finsupp.mem_support_iff.mp i.property))
  have hnp : ∑ i,p' i=1 := by
    have hh:=hp.2
    rw [expect_support_index] at hh
    simp only [mul_one] at hh
    exact hh
  have hq' (j : J) : 0<q' j:=hpos j j.property
  have hnq : ∑ j,q' j=1 := by
    have hh:=hq.1.2
    rw [expect_support_index] at hh
    simp only [mul_one] at hh
    exact hh
  have hHC (j : J) (x : X) : commensurable (H j) (B x) := commens_trans j.val.property (hcom x0 x)
  have hlow (i : I) (x : X) : relDist (B (s i)) (B x)≤relDist (B x) (B (s i)) := by
    have hh:=relativeHeight_diff A (B x) (B (s i)) (hcom x0 x) (hcom x0 (s i)) (hcom x (s i))
    have hz : relativeHeight A (B (s i))=0 := i.val.property
    have h1:=hA x
    omega
  have hsame (i i' : I) : relDist (B (s i)) (B (s i'))=relDist (B (s i')) (B (s i)) := by
    have hh:=relativeHeight_diff A (B (s i)) (B (s i')) (hcom x0 (s i)) (hcom x0 (s i')) (hcom (s i) (s i'))
    have h1 : relativeHeight A (B (s i))=0:=i.val.property
    have h2 : relativeHeight A (B (s i'))=0:=i'.val.property
    omega
  have hL (Y : S) : relLoss (B∘s) p' l Y=lawExpect (fun t=>f t Y) p := by
    rw [expect_support_index]
    unfold relLoss f gameCost relCost
    apply Finset.sum_congr rfl
    intro i _
    change p i*(l*(relDist (B (s i)) Y:ℝ)+(1-l)*(relDist (Y:Submodule K V) (B (s i)):ℝ))=_
    ring
  have hvj (j : J) : relLoss (B∘s) p' l (H j)=α := by
    change relLoss (B∘s) p' l j.val=α
    rw [hL]
    exact saddle_support_exact f α p q hp hq.1 hD (fun t _=>hq.2 t) j (hq' j)
  have hnear (j : J) (Y : Submodule K V) (h1 : relFinite Y (H j)) (h2 : relFinite (H j) Y) :
      relLoss (B∘s) p' l (H j)≤relLoss (B∘s) p' l Y := by
    let Y' : S:=⟨Y,commens_trans ⟨h1,h2⟩ j.val.property⟩
    rw [hvj]
    change α≤relLoss (B∘s) p' l Y'
    rw [hL]
    exact hD Y'
  have hmax' (x : X) (he : ∀ i : I,relDist (B (s i)) (B x)=relDist (B x) (B (s i))) :
      ∑ j,q' j*relCost (B x) (H j) (1-l)≤α := by
    obtain ⟨i,hi⟩:=law_support_nonempty p hp
    let i' : I:=⟨i,hi⟩
    have hh:=relativeHeight_diff A (B x) (B (s i')) (hcom x0 x) (hcom x0 (s i')) (hcom x (s i'))
    have hz : relativeHeight A (B (s i'))=0:=i'.val.property
    have he':=he i'
    have htx : relativeHeight A (B x)=0 := by omega
    let t : T:=⟨x,htx⟩
    have hh':=hq.2 t
    rw [expect_support_index] at hh'
    exact hh'
  refine ⟨H j0,fun g=>?_,fun x=>⟨(hHC j0 x).1,(hHC j0 x).2,?_⟩⟩
  · exact congrArg Subtype.val (hinv H0 (hpos H0 hH0) g)
  · exact minimax_chain_bounds B s H j0 p' q' l α k hk hp' hnp hq' hnq hl hlo hhi
      hcom hd hHC hlow hsame (fun j=>hleast j j.property) hnear hvj hmax' x

end DotExplore.MultiOrbit

end
