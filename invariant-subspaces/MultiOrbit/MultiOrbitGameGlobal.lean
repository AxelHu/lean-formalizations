module
public import MultiOrbit.MultiOrbitGameFiniteValues

@[expose] public section

open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
variable {T S Z : Type*} [Fintype Z]

/-- Restrict an actual law to a set containing all its support and use
ordinary finite coordinates if that set is finite. -/
theorem expect_subtypeDomain (p : S→₀ℝ) (L : Set S)
    (h : ∀ x∈p.support,x∈L) (w : S→ℝ) :
    lawExpect (fun x : L=>w x) (p.subtypeDomain (·∈L))=lawExpect w p := by
  rw [lawExpect,Finsupp.linearCombination_apply,lawExpect,Finsupp.linearCombination_apply]
  exact Finsupp.sum_subtypeDomain_index (h:=fun x (b:ℝ)=>b*w x) h

/-- Finite-range two-stage games with a finite code that uniquely labels
the union of optimal supports have an exact global saddle law. Its
support is within the same finite family of actual optimal points,
even when the test type is infinite. -/
theorem global_game_of_finite_values [DecidableEq T]
    (f : T→S→ℝ) (v : S→ℝ) (t0 : T)
    (g : (E : Finset T)→OptimalGame f v (insert t0 E))
    (key : S→Z)
    (hfin : (Set.range fun E=>((g E).α,(g E).β)).Finite)
    (hunique : ∀ E r s,PrimalOn f (insert t0 E) (g E).α r→PrimalOn f (insert t0 E) (g E).α s→
      lawExpect v r=(g E).β→lawExpect v s=(g E).β→
      ∀ x y,0<r x→0<s y→key x=key y→x=y) :
    ∃ (p : T→₀ℝ) (q : S→₀ℝ) (α β : ℝ),
      IsLaw p ∧ (∀ x,α≤lawExpect (fun t=>f t x) p) ∧
      IsPrimal f α q ∧ lawExpect v q=β ∧
      (∀ r,IsPrimal f α r→lawExpect v r≤β) ∧
      (∀ r s,IsPrimal f α r→IsPrimal f α s→
        lawExpect v r=β→lawExpect v s=β→∀ x y,0<r x→0<s y→key x=key y→x=y) := by
  classical
  let α (E : Finset T):=(g E).α
  let β (E : Finset T):=(g E).β
  have ha : (Set.range α).Finite := by
    apply (hfin.image Prod.fst).subset
    rintro _ ⟨E,rfl⟩
    exact ⟨((g E).α,(g E).β),⟨E,rfl⟩,rfl⟩
  have hb : (Set.range β).Finite := by
    apply (hfin.image Prod.snd).subset
    rintro _ ⟨E,rfl⟩
    exact ⟨((g E).α,(g E).β),⟨E,rfl⟩,rfl⟩
  have hmono (E F : Finset T) (hEF : E⊆F) : α E≤α F :=
    (game_values_mono (g E) (g F) (Finset.insert_subset_insert t0 hEF)).1
  have hanti (E F : Finset T) (hEF : E⊆F) (he : α E=α F) : β F≤β E :=
    (game_values_mono (g E) (g F) (Finset.insert_subset_insert t0 hEF)).2 he
  obtain ⟨E1,_,hstable⟩:=stabilize_two_objectives α β ∅ ha hmono
    (fun _=>hb.subset (Set.image_subset_range _ _)) hanti
  let a:=α E1
  let b:=β E1
  let L : Set S:={x|∃ r : S→₀ℝ,PrimalOn f (insert t0 E1) a r∧ lawExpect v r=b∧0<r x}
  have hinj : Set.InjOn key L := by
    intro x hx y hy he
    obtain ⟨r,hr,hvr,hxr⟩:=hx
    obtain ⟨s,hs,hvs,hys⟩:=hy
    exact hunique E1 r s hr hs hvr hvs x y hxr hys he
  let : Finite L:=Finite.of_injective (fun x : L=>key x) (fun x y he=>Subtype.ext (hinj x.property y.property he))
  let : Fintype L:=Fintype.ofFinite _
  have hF (E : Finset T) : ∃ w : L→ℝ,(∀ x,0≤w x) ∧ (∑ x,w x=1) ∧
      (∑ x,w x*v x=b) ∧ ∀ t∈E,∑ x,w x*f t x≤a := by
    let F:=E1∪E
    have hsub : E1⊆F := Finset.subset_union_left
    have hs:=hstable F hsub
    let r:=(g F).q
    have hpr : PrimalOn f (insert t0 E1) a r := by
      refine ⟨(g F).primal.1,fun t ht=>?_⟩
      change lawExpect (f t) r≤α E1
      rw [←hs.1]
      exact (g F).primal.2 t (Finset.insert_subset_insert t0 hsub ht)
    have hv : lawExpect v r=b := (g F).potential.trans hs.2
    have hrL (x : S) (hx : x∈r.support) : x∈L :=
      ⟨r,hpr,hv,lt_of_le_of_ne (hpr.1.1 x) (Ne.symm (Finsupp.mem_support_iff.mp hx))⟩
    let s:=r.subtypeDomain (·∈L)
    have he (w : S→ℝ) : ∑ x : L,s x*w x=lawExpect w r := by
      rw [←expect_subtypeDomain r L hrL]
      rw [lawExpect,Finsupp.linearCombination_apply,Finsupp.sum_fintype (h:=fun _=>by simp)]
      rfl
    refine ⟨fun x=>s x,fun x=>hpr.1.1 x,?_,?_,fun t ht=>?_⟩
    · simpa using (he (fun _=>1)).trans hpr.1.2
    · exact (he v).trans hv
    · rw [he]
      change lawExpect (f t) r≤α E1
      rw [←hs.1]
      exact (g F).primal.2 t (Finset.mem_insert_of_mem (Finset.mem_union_right E1 ht))
  obtain ⟨w,hw,hnw,hv,ht⟩:=finite_simplex_fip (fun t (x : L)=>f t x) (fun x=>v x) a b hF
  let q:=(finLaw w).mapDomain (Subtype.val : L→S)
  have hq : IsPrimal f a q := ⟨isLaw_map _ _ (isLaw_finLaw w hw hnw),fun t=>by
    rw [expect_map,expect_finLaw]
    exact ht t⟩
  have hqv : lawExpect v q=b := by rw [expect_map,expect_finLaw]; exact hv
  refine ⟨(g E1).p,q,a,b,(g E1).dual.1,(g E1).dual.2.2,hq,hqv,?_,?_⟩
  · intro r hr
    exact (g E1).optimal r ⟨hr.1,fun t _=>hr.2 t⟩
  · intro r s hr hs hvr hvs x y hx hy he
    exact hunique E1 r s ⟨hr.1,fun t _=>hr.2 t⟩ ⟨hs.1,fun t _=>hs.2 t⟩ hvr hvs x y hx hy he

end DotExplore.MultiOrbit

end
