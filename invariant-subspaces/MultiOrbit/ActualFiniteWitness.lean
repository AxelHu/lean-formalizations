module
public import MultiOrbit.FiniteWitnessBound
public import MultiOrbit.MultiOrbitActualGlobal

@[expose] public section

open Module
open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V T : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Explicit k-only finite witness for the entire two-level optimum set,
without the final global simplex FIP. -/
theorem actual_bounded_finite_witness
    (A : Submodule K V) (B : T→Submodule K V) (t0 : T) (h0 : B t0=A)
    (k : ℕ) (hk : 1≤k) (hf : ∀ i j,commensurable (B i) (B j))
    (hd : ∀ i j,relDist (B i) (B j)≤k)
    (l : ℝ) (hl : 0<l) (hlo : (k:ℝ)<l*((k:ℝ)^2+1))
    (hhi : l<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)) :
    let N:=k^2+k+2
    let C:=2^N * 2^(((k^2+1)*(k+2))^N)
    let M:=((k^2+k+1)*(2*k+2))^N
    ∃ E : Finset T,t0∈E ∧ E.card≤1+C*M ∧
      ∃ g : OptimalGame (gameCost A B l) (gamePotential A) E,
        ∀ r,PrimalOn (gameCost A B l) E g.α r→lawExpect (gamePotential A) r=g.β→
          IsPrimal (gameCost A B l) g.α r := by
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
  obtain ⟨code,hcode⟩:=finite_coded_game_value_certificate f v (fun E=>insert t0 E) g key value pot hinj hpay hpot
  let R1:=Fin (k^2+k+1)×Fin (2*k+2)
  let value1 (r : R1):=l*(r.1.val:ℝ)+(1-l)*(r.2.val:ℝ)
  have hrows (E : Finset T) : ∃ J : Finset T,J.card≤(Fintype.card R1)^(Fintype.card Z) ∧
      ∀ r,PrimalOn f (insert t0 E) (g E).α r→lawExpect v r=(g E).β→
        (∀ t∈J,lawExpect (f t) r≤(g E).α)→IsPrimal f (g E).α r := by
    apply finite_witness_rows f v (insert t0 E) (g E).α (g E).β key value1 (hu E)
    intro r hr _ X hX t
    have hXs : X∈r.support:=Finsupp.mem_support_iff.mpr hX.ne'
    have hbound:=hg E r hr X hXs t0 (Finset.mem_insert_self _ _)
    rw [h0] at hbound
    have hXA : commensurable (X:Submodule K V) A:=X.property
    have hAt : commensurable A (B t):=by rw [←h0]; exact hf t0 t
    have hta : relDist (B t) A≤k:=by rw [←h0]; exact hd t t0
    have hat : relDist A (B t)≤k:=by rw [←h0]; exact hd t0 t
    have h1 : relDist (B t) X≤k^2+k := by
      have hh:=(relFinite_triangle hAt.2 hXA.2).2
      omega
    have h2 : relDist (X:Submodule K V) (B t)≤2*k+1 := by
      have hh:=(relFinite_triangle hXA.1 hAt.1).2
      omega
    refine ⟨(⟨relDist (B t) X,by omega⟩,⟨relDist (X:Submodule K V) (B t),by omega⟩),?_⟩
    unfold value1 f gameCost relCost
    ring
  obtain ⟨E,hcard,hstable,_,_⟩:=bounded_finite_witness f v t0 g code hcode
    ((Fintype.card R1)^(Fintype.card Z)) hrows
  have hz : Fintype.card Z=k^2+k+2 := by
    unfold Z
    rw [Fintype.card_coe,Int.card_Icc]
    have he : ((k:ℤ)+1)+1-(-(k:ℤ)^2)=((k^2+k+2:ℕ):ℤ) := by push_cast; ring
    rw [he]
    exact Int.toNat_natCast _
  have hr : Fintype.card R=(k^2+1)*(k+2) := by unfold R; simp
  have hr1 : Fintype.card R1=(k^2+k+1)*(2*k+2) := by unfold R1; simp
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_finset,Fintype.card_fun,hz,hr,hr1] at hcard
  refine ⟨insert t0 E,Finset.mem_insert_self _ _,?_,g E,hstable⟩
  exact (Finset.card_insert_le _ _).trans (by omega)

/-- Exact full saddle from the bounded finite witness, with no final
finite-simplex intersection. This has the same original-input interface
as actual_global_optimal. -/
theorem actual_global_optimal_finite_witness
    (A : Submodule K V) (B : T→Submodule K V) (t0 : T) (h0 : B t0=A)
    (k : ℕ) (hk : 1≤k) (hf : ∀ i j,commensurable (B i) (B j))
    (hd : ∀ i j,relDist (B i) (B j)≤k)
    (l : ℝ) (hl : 0<l) (hlo : (k:ℝ)<l*((k:ℝ)^2+1))
    (hhi : l<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)) :
    ∃ (p : T→₀ℝ) (q : (commensLattice A)→₀ℝ) (α β : ℝ),
      IsLaw p ∧ (∀ X,α≤lawExpect (fun t=>gameCost A B l t X) p) ∧
      IsPrimal (gameCost A B l) α q ∧ lawExpect (gamePotential A) q=β ∧
      (∀ r,IsPrimal (gameCost A B l) α r→lawExpect (gamePotential A) r≤β) := by
  obtain ⟨E,_,_,g,hg⟩:=actual_bounded_finite_witness A B t0 h0 k hk hf hd l hl hlo hhi
  exact ⟨g.p,g.q,g.α,g.β,g.dual.1,g.dual.2.2,hg _ g.primal g.potential,g.potential,
    fun r hr=>g.optimal r ⟨hr.1,fun t _=>hr.2 t⟩⟩

end DotExplore.MultiOrbit

end
