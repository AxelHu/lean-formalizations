module
public import MultiOrbit.MultiOrbitLawBridge

@[expose] public section

open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
variable {I S : Type*}

theorem law_support_nonempty (p : S→₀ℝ) (hp : IsLaw p) : p.support.Nonempty := by
  by_contra hn
  rw [Finset.not_nonempty_iff_eq_empty] at hn
  have hh:=hp.2
  rw [lawExpect_support,hn,Finset.sum_empty] at hh
  norm_num at hh

/-- Maximize an additional real profile coordinate over all primal laws
at a fixed value. All positive support points belong to D, where the
joint profile is finite. The optimizer uses actual chosen representatives. -/
theorem finite_profile_potential_max
    (f : I→S→ℝ) (v : S→ℝ) (α : ℝ) (D : Set S)
    (q0 : S→₀ℝ) (hq0 : IsPrimal f α q0)
    (hD : ∀ q,IsPrimal f α q→∀ x∈q.support,x∈D)
    (hfin : ((fun x=>(v x,fun i=>f i x)) '' D).Finite) :
    ∃ (q : S→₀ℝ) (β : ℝ),IsPrimal f α q ∧ lawExpect v q=β ∧
      ∀ r,IsPrimal f α r→lawExpect v r≤β := by
  classical
  let P:=(fun x=>(v x,fun i=>f i x)) '' D
  let J:=↥P
  let : Fintype J:=hfin.fintype
  obtain ⟨x0,hx0⟩:=law_support_nonempty q0 hq0.1
  let j0:J:=⟨(v x0,fun i=>f i x0),⟨x0,hD q0 hq0 x0 hx0,rfl⟩⟩
  let encode (x : S) : J:=if hx : x∈D then ⟨(v x,fun i=>f i x),⟨x,hx,rfl⟩⟩ else j0
  let pick (j : J) : S:=Classical.choose j.property
  have hpick (j : J) : (v (pick j),fun i=>f i (pick j))=j.val :=
    (Classical.choose_spec j.property).2
  have he (x : S) (hx : x∈D) : (encode x).val=(v x,fun i=>f i x) := by simp [encode,hx]
  let C : Set (J→ℝ):=gameSimplex J∩(⋂ i,{r | ∑ j,r j*(j.val.2 i)≤α})
  have hC : IsCompact C := (gameSimplex_compact J).inter_right
    (isClosed_iInter fun _=>isClosed_le (by fun_prop) continuous_const)
  have transform (r : S→₀ℝ) (hr : IsPrimal f α r) :
      (fun j : J=>(r.mapDomain encode) j)∈C ∧
        (∑ j,(r.mapDomain encode) j*j.val.1)=lawExpect v r := by
    let s:=r.mapDomain encode
    have hs:=isLaw_map encode r hr.1
    have hm : ∑ j,s j=1 := by
      have hh:=hs.2
      rw [lawExpect,Finsupp.linearCombination_apply,Finsupp.sum_fintype (h:=fun _=>by simp)] at hh
      simpa using hh
    have hEx (w : J→ℝ) : ∑ j,s j*w j=lawExpect (w∘encode) r := by
      rw [←expect_map w encode r]
      rw [lawExpect,Finsupp.linearCombination_apply,Finsupp.sum_fintype (h:=fun _=>by simp)]
      rfl
    refine ⟨⟨⟨hs.1,hm⟩,?_⟩,?_⟩
    · apply Set.mem_iInter.mpr
      intro i
      change ∑ j,s j*(j.val.2 i)≤α
      rw [hEx]
      have hh : lawExpect ((fun j:J=>j.val.2 i)∘encode) r=lawExpect (f i) r :=
        expect_eq_on_support r (fun x hx=>by change (encode x).val.2 i=f i x; rw [he x (hD r hr x hx)])
      rw [hh]
      exact hr.2 i
    · change ∑ j,s j*(j.val.1)=lawExpect v r
      rw [hEx]
      exact expect_eq_on_support r fun x hx=>by change (encode x).val.1=v x; rw [he x (hD r hr x hx)]
  obtain ⟨m,hm,hmax⟩:=hC.exists_isMaxOn ⟨_,(transform q0 hq0).1⟩
    (show Continuous (fun r:J→ℝ=>∑ j,r j*j.val.1) by fun_prop).continuousOn
  let q:=(finLaw m).mapDomain pick
  have hβ : lawExpect v q=∑ j,m j*j.val.1 := by
    rw [expect_map,expect_finLaw]
    apply Finset.sum_congr rfl
    intro j _
    change m j*v (pick j)=m j*j.val.1
    rw [show v (pick j)=j.val.1 from congrArg Prod.fst (hpick j)]
  have hpr : IsPrimal f α q := by
    refine ⟨isLaw_map _ _ (isLaw_finLaw m hm.1.1 hm.1.2),fun i=>?_⟩
    rw [expect_map,expect_finLaw]
    have hh : ∑ j,m j*((f i∘pick) j)=∑ j,m j*(j.val.2 i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show (f i∘pick) j=j.val.2 i from congrFun (congrArg Prod.snd (hpick j)) i]
    rw [hh]
    exact Set.mem_iInter.mp hm.2 i
  refine ⟨q,∑ j,m j*j.val.1,hpr,hβ,fun r hr=>?_⟩
  rw [←(transform r hr).2]
  exact hmax (transform r hr).1

end DotExplore.MultiOrbit

end
