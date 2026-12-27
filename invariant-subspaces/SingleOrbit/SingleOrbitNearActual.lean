module
public import SingleOrbit.SingleOrbitRankModel
public import SingleOrbit.SingleOrbitLaw

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.SingleOrbit
variable {K V X G : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def relCost (B S : Submodule K V) (t : ℝ) : ℝ :=
  (1-t)*(relDist B S:ℝ)+t*(relDist S B:ℝ)

theorem relCost_submod (B S U : Submodule K V) (t : ℝ)
    (hBS : commensurable B S) (hBU : commensurable B U) (hSU : commensurable S U) :
    relCost B (S⊓U) t+relCost B (S⊔U) t≤relCost B S t+relCost B U t :=
  relative_cost_sub B S U t hBS hBU hSU

theorem relCost_slope (A B S U : Submodule K V) (v w : ℝ)
    (hAS : commensurable A S) (hAU : commensurable A U)
    (hBS : commensurable B S) (hBU : commensurable B U)
    (hSU : commensurable S U) :
    (relCost B S w-relCost B U w)-(relCost B S v-relCost B U v)=
      (w-v)*((relativeHeight A S:ℝ)-(relativeHeight A U:ℝ)) := by
  have h1 := relativeHeight_diff A S U hAS hAU hSU
  have h2 := relativeHeight_diff B S U hBS hBU hSU
  have hh : relativeHeight A S-relativeHeight A U=relativeHeight B S-relativeHeight B U := h1.trans h2.symm
  have hR : (relativeHeight A S:ℝ)-(relativeHeight A U:ℝ)=
      (relativeHeight B S:ℝ)-(relativeHeight B U:ℝ) := by exact_mod_cast hh
  rw [hR]
  unfold relCost relativeHeight
  push_cast
  ring

theorem relCost_equiv (B S : Submodule K V) (t : ℝ) (e : V≃ₗ[K]V) :
    relCost (B.map e.toLinearMap) (S.map e.toLinearMap) t=relCost B S t := by
  unfold relCost
  rw [relDist_equiv_map,relDist_equiv_map]

theorem commens_equiv (A B : Submodule K V) (e : V≃ₗ[K]V) (h : commensurable A B) :
    commensurable (A.map e.toLinearMap) (B.map e.toLinearMap) :=
  ⟨(relFinite_map _ _ _ (by rw [LinearMap.ker_eq_bot.mpr e.injective]; exact bot_le)).mpr h.1,
    (relFinite_map _ _ _ (by rw [LinearMap.ker_eq_bot.mpr e.injective]; exact bot_le)).mpr h.2⟩

/-- Actual induced permutation of a commensurability class; the inverse
needs only commensurability of the inverse image of the anchor. -/
noncomputable def commensPerm (A : Submodule K V) (e : V≃ₗ[K]V)
    (he : commensurable (A.map e.toLinearMap) A)
    (he' : commensurable (A.map e.symm.toLinearMap) A) :
    Equiv.Perm (commensLattice A) where
  toFun S:=⟨S.val.map e.toLinearMap,commens_trans (commens_equiv S.val A e S.property) he⟩
  invFun S:=⟨S.val.map e.symm.toLinearMap,commens_trans (commens_equiv S.val A e.symm S.property) he'⟩
  left_inv S:=by
    apply Subtype.ext
    change (S.val.map e.toLinearMap).map e.symm.toLinearMap=S.val
    rw [←Submodule.map_comp]
    simp
  right_inv S:=by
    apply Subtype.ext
    change (S.val.map e.symm.toLinearMap).map e.toLinearMap=S.val
    rw [←Submodule.map_comp]
    simp

/-- The required single-interval near-minimizer certificate is proved
for actual arbitrary-dimensional subspaces, from the original raw
bounded distances and genuine equivariant family. -/
theorem orbit_certificate_exists [Nonempty X]
    (B : X→Submodule K V) (T : G→V≃ₗ[K]V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (T g).toLinearMap=B (π g x))
    (k : ℕ) (hk : 1≤k)
    (hf : ∀ x y,relFinite (B x) (B y))
    (hpair : ∀ x y,relDist (B x) (B y)≤k) :
    OrbitCertificate B T k := by
  classical
  let x0 : X:=Classical.choice inferInstance
  let A:=B x0
  let S:=commensLattice A
  have hA (x : X) : commensurable (B x) A := ⟨hf x x0,hf x0 x⟩
  have hAA : commensurable A A := hA x0
  let a0 : S := ⟨A,hAA⟩
  have hS : Nonempty S := ⟨a0⟩
  have hc (u v : S) : commensurable u.val v.val := commens_trans u.property ⟨v.property.2,v.property.1⟩
  have hcB (x : X) (u : S) : commensurable (B x) u.val := commens_trans (hA x) ⟨u.property.2,u.property.1⟩
  have hie (g : G) : commensurable (A.map (T g).toLinearMap) A := by
    change commensurable ((B x0).map (T g).toLinearMap) A
    rw [hm]
    exact hA _
  have hie' (g : G) : commensurable (A.map (T g).symm.toLinearMap) A := by
    have hh:=hm g ((π g).symm x0)
    rw [(π g).apply_symm_apply] at hh
    have he : A.map (T g).symm.toLinearMap=B ((π g).symm x0) := by
      change (B x0).map (T g).symm.toLinearMap=_
      rw [←hh,←Submodule.map_comp]
      simp
    rw [he]
    exact hA _
  let γ (g : G) : Equiv.Perm S := commensPerm A (T g) (hie g) (hie' g)
  let f (μ : FinLaw X) (t : ℝ) (s : S) := μ.mean (fun x=>relCost (B x) s.val t)
  let height (s : S) := relativeHeight A s.val
  let L : ℝ := (k:ℝ)/((k:ℝ)^2+1)
  let U : ℝ := ((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hL : 0<L := by unfold L; positivity
  have hU : U<1 := by
    unfold U
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hLU : L<U := by
    unfold L U
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  let lo:=(2*L+U)/3
  let hi:=(L+2*U)/3
  have hloL : L<lo := by unfold lo; linarith
  have hhiU : hi<U := by unfold hi; linarith
  have hlohi : lo<hi := by unfold lo hi; linarith
  have hlo0 : 0<lo := hL.trans hloL
  have hhi1 : hi<1 := hhiU.trans hU
  have hpos : 0<(k:ℝ)^2+1 := by positivity
  have hmargin : (k:ℝ)<lo*((k:ℝ)^2+1) := (div_lt_iff₀ hpos).mp hloL
  let τ:=min ((lo*((k:ℝ)^2+1)-(k:ℝ))/2) ((U-hi)/2)
  have hτ : 0<τ := by unfold τ; exact lt_min (by linarith) (by linarith)
  have hτlo : τ≤(lo*((k:ℝ)^2+1)-(k:ℝ))/2 := min_le_left _ _
  have hτhi : τ≤(U-hi)/2 := min_le_right _ _
  let t0:=1-hi
  let t1:=1-lo
  let η:=min t0 (1-t1)
  have hη : 0<η := by unfold η t0 t1; exact lt_min (by linarith) (by linarith)
  have hη1 : η≤t0:=min_le_left _ _
  have hη2 : η≤1-t1:=min_le_right _ _
  obtain ⟨N,hN⟩:=exists_nat_gt (2*(k:ℝ)+((k:ℝ)+1)/η)
  let gap:=(t1-t0)/(2*(N:ℝ)+2)
  have hgap : 0<gap := by unfold gap t0 t1; exact div_pos (by linarith) (by positivity)
  let t (i : Fin (2*N+2)) : ℝ := t0+gap*(i.val:ℝ)
  have ht0 (i : Fin (2*N+2)) : t0≤t i := by unfold t; exact le_add_of_nonneg_right (by positivity)
  have ht1 (i : Fin (2*N+2)) : t i≤t1 := by
    have hiR : (i.val:ℝ)≤2*(N:ℝ)+2 := by exact_mod_cast (show i.val≤2*N+2 from i.isLt.le)
    have hmul:=mul_le_mul_of_nonneg_left hiR hgap.le
    have he : gap*(2*(N:ℝ)+2)=t1-t0 := by unfold gap; field_simp
    unfold t
    linarith
  let δ:=min (gap/32) (min (1/16:ℝ) (τ/8))
  have hδ : 0<δ := by unfold δ; exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδg : δ≤gap/32:=min_le_left _ _
  have hδ1 : δ≤1/16:=(min_le_right _ _).trans (min_le_left _ _)
  have hδτ : δ≤τ/8:=(min_le_right _ _).trans (min_le_right _ _)
  have ht_gap (i j : Fin (2*N+2)) (hij : i<j) : 16*δ<t j-t i := by
    have hh : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from hij)
    have hm' := mul_le_mul_of_nonneg_left hh hgap.le
    unfold t
    nlinarith [hm']
  have htpos (i : Fin (2*N+2)) : 0<t i := hη.trans_le (hη1.trans (ht0 i))
  have htlt (i : Fin (2*N+2)) : t i<1 := by have := ht1 i; unfold t1 at this; linarith
  have hf0 (μ : FinLaw X) (i : Fin (2*N+2)) (s : S) : 0≤f μ (t i) s := by
    unfold f FinLaw.mean relCost
    apply Finset.sum_nonneg
    intro j _
    have h1:=μ.nonneg j
    have h2:=htpos i
    have h3:=htlt i
    positivity
  have hfR (μ : FinLaw X) (i : Fin (2*N+2)) : ∃ s : S,f μ (t i) s≤(k:ℝ) := by
    refine ⟨a0,?_⟩
    unfold f
    rw [←FinLaw.mean_const μ (k:ℝ)]
    apply FinLaw.mean_le_mean
    intro x
    have h1 : (relDist (B x) A:ℝ)≤k := by exact_mod_cast hpair x x0
    have h2 : (relDist A (B x):ℝ)≤k := by exact_mod_cast hpair x0 x
    have ht2:=htpos i
    have ht3:=htlt i
    change relCost (B x) A (t i)≤_
    unfold relCost
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤1-t i by linarith),
      mul_le_mul_of_nonneg_left h2 ht2.le]
  have hsub (μ : FinLaw X) (i : Fin (2*N+2)) (s u : S) :
      f μ (t i) (s⊓u)+f μ (t i) (s⊔u)≤f μ (t i) s+f μ (t i) u := by
    unfold f
    rw [←FinLaw.mean_add,←FinLaw.mean_add]
    apply FinLaw.mean_le_mean
    intro x
    exact relCost_submod (B x) s.val u.val (t i) (hcB x s) (hcB x u) (hc s u)
  have hslope (μ : FinLaw X) (i j : Fin (2*N+2)) (s u : S) :
      (f μ (t j) s-f μ (t j) u)-(f μ (t i) s-f μ (t i) u)=
        (t j-t i)*((height s:ℝ)-(height u:ℝ)) := by
    unfold f
    rw [←FinLaw.mean_sub,←FinLaw.mean_sub,←FinLaw.mean_sub,
      ←FinLaw.mean_const μ ((t j-t i)*((height s:ℝ)-(height u:ℝ)))]
    congr 1
    funext x
    exact relCost_slope A (B x) s.val u.val (t i) (t j)
      ⟨s.property.2,s.property.1⟩ ⟨u.property.2,u.property.1⟩ (hcB x s) (hcB x u) (hc s u)
  have hheight (s u : S) (hsu : s<u) : height s<height u :=
    relativeHeight_strict A s.val u.val ⟨s.property.2,s.property.1⟩
      ⟨u.property.2,u.property.1⟩ (hc s u) hsu
  have hbounded (μ : FinLaw X) (i : Fin (2*N+2)) (s : S) (hs : f μ (t i) s≤(k:ℝ)+1) :
      -(N:ℤ)≤height s ∧ height s≤N := by
    let d1:=(relDist s.val A:ℝ)
    let d2:=(relDist A s.val:ℝ)
    have hηt : η≤t i := hη1.trans (ht0 i)
    have hηt' : η≤1-t i := by have:=ht1 i; linarith
    have hh (x : X) : η*(d1+d2-2*(k:ℝ))≤relCost (B x) s.val (t i) := by
      have h1 : d1≤(relDist s.val (B x):ℝ)+(k:ℝ) := by
        have h := (relFinite_triangle (hcB x s).2 (hA x).1).2
        have h' : relDist s.val A≤relDist s.val (B x)+k:=h.trans (Nat.add_le_add_left (hpair x x0) _)
        unfold d1
        exact_mod_cast h'
      have h2 : d2≤(k:ℝ)+(relDist (B x) s.val:ℝ) := by
        have h := (relFinite_triangle (hA x).2 (hcB x s).1).2
        have h' : relDist A s.val≤k+relDist (B x) s.val:=h.trans (Nat.add_le_add_right (hpair x0 x) _)
        unfold d2
        exact_mod_cast h'
      have hm1 := mul_le_mul_of_nonneg_left (show d1+d2-2*(k:ℝ)≤
        (relDist s.val (B x):ℝ)+(relDist (B x) s.val:ℝ) by linarith) hη.le
      have hm2 := mul_le_mul_of_nonneg_right hηt (show 0≤(relDist s.val (B x):ℝ) by positivity)
      have hm3 := mul_le_mul_of_nonneg_right hηt' (show 0≤(relDist (B x) s.val:ℝ) by positivity)
      unfold relCost
      nlinarith
    have hmean := FinLaw.mean_le_mean μ (fun _=>η*(d1+d2-2*(k:ℝ))) (fun x=>relCost (B x) s.val (t i)) hh
    rw [FinLaw.mean_const] at hmean
    have hdiv : d1+d2-2*(k:ℝ)≤((k:ℝ)+1)/η := (le_div_iff₀ hη).mpr (by unfold f at hs; nlinarith)
    have hsum : d1+d2≤(N:ℝ) := by linarith
    have h1 : 0≤d1 := by unfold d1; positivity
    have h2 : 0≤d2 := by unfold d2; positivity
    have hl : -(N:ℝ)≤d1-d2 := by linarith
    have hu : d1-d2≤(N:ℝ) := by linarith
    unfold height relativeHeight
    unfold d1 d2 at hl hu
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  have hmix (μ : FinLaw X) (g : G) (i : Fin (2*N+2)) (s : S) :
      f (μ.mix (π g)) (t i) s=(f μ (t i) s+f μ (t i) ((γ g).symm s))/2 := by
    unfold f
    rw [FinLaw.mean_mix]
    have he : ((γ g).symm s).val.map (T g).toLinearMap=s.val := by
      change (γ g ((γ g).symm s)).val=s.val
      rw [(γ g).apply_symm_apply]
    congr 2
    congr 1
    funext x
    change relCost (B (π g x)) s.val (t i)=relCost (B x) ((γ g).symm s).val (t i)
    rw [←hm g x,←he,relCost_equiv]
  obtain ⟨μ,i,H,hfixed,hnear⟩ := near_selector f height γ (fun μ g=>μ.mix (π g)) N t δ τ k
    hδ (by linarith) (by linarith) ht_gap hf0 hfR hsub hslope hheight hbounded hmix
  let l:=1-t i
  have hl : 0<l := by unfold l; linarith [htlt i]
  have hlLo : lo≤l := by unfold l; have hh:=ht1 i; unfold t1 at hh; linarith
  have hlHi : l≤hi := by unfold l; have hh:=ht0 i; unfold t0 at hh; linarith
  refine ⟨μ.n,μ.point,μ.weight,l,τ,H.val,μ.nonneg,μ.norm,hl,hτ.le,?_,?_,?_,?_,?_⟩
  · intro g
    exact congrArg Subtype.val (hfixed g)
  · intro x
    exact commens_trans H.property ⟨(hA x).2,(hA x).1⟩
  · intro W hWH hHW
    let W' : S := ⟨W,commens_trans ⟨hWH,hHW⟩ H.property⟩
    have he := hnear W'
    unfold f FinLaw.mean relCost at he
    unfold relLoss
    have hlt : 1-l=t i := by unfold l; ring
    simp only [Function.comp_apply,hlt]
    exact he
  · have hmul := mul_le_mul_of_nonneg_right hlLo hpos.le
    linarith
  · unfold U at hτhi
    linarith

/-- Unconditional single-orbit result: arbitrary field, ambient and
orbit cardinality, with explicitly finite directed quotient distances. -/
theorem arbitrary_single_orbit_bounds [Nonempty X]
    (B : X→Submodule K V) (T : G→V≃ₗ[K]V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (T g).toLinearMap=B (π g x))
    (htrans : ∀ x y,∃ g,π g x=y)
    (k : ℕ) (hf : ∀ x y,relFinite (B x) (B y))
    (hpair : ∀ x y,relDist (B x) (B y)≤k) :
    ∃ H : Submodule K V,(∀ g,H.map (T g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧
        relDist H (B x)≤k ∧ relDist (B x) H≤k^2 :=
  arbitrary_single_orbit_bounds_of_certificate B T π hm htrans k hf hpair
    (fun hk=>orbit_certificate_exists B T π hm k hk hf hpair)

end DotExplore.SingleOrbit

end
