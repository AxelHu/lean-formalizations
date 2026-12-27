module
public import FractionalOrbit.PackingBest

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.Packing
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V] [Fintype I]

/-- Nonnegative weights suffice for closure of tight tests under sum. -/
theorem tight_sup_nonnegative (U : I→Submodule K V) (y : I→ℚ)
    (hy : ∀ i,0≤y i) (hf : feasible U y) (A B : Submodule K V)
    (hA : tight U y A) (hB : tight U y B) : tight U y (A⊔B) := by
  have hdim : (finrank K (A⊔B : Submodule K V):ℚ)+finrank K (A⊓B : Submodule K V)=
      (finrank K A:ℚ)+finrank K B := by exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B
  have hh : rowValue y (profile U A)+rowValue y (profile U B)≤
      rowValue y (profile U (A⊓B))+rowValue y (profile U (A⊔B)) := by
    unfold rowValue
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast profile_super U A B i) (hy i)
  unfold tight at *
  have hI := hf (A⊓B)
  have hS := hf (A⊔B)
  linarith

/-- Advance a single weight until its upper bound or a genuine tight test is reached. -/
theorem repair_one_coordinate (U : I→Submodule K V) (x y : I→ℚ)
    (_hy : ∀ i,0≤y i) (hle : ∀ i,y i≤x i) (hf : feasible U y) (i : I) :
    ∃ z : I→ℚ, (∀ j,y j≤z j) ∧ (∀ j,z j≤x j) ∧ feasible U z ∧
      (z i=x i ∨ ∃ A : Submodule K V,tight U z A ∧ 0<profile U A i) := by
  classical
  let R := (finite_profiles U).toFinset
  let S := R.filter (fun c=>0<c.1 i)
  let f : ((I→ℕ)×ℕ)→ℚ := fun c=>((c.2:ℚ)-rowValue y c.1)/(c.1 i:ℚ)
  let C := insert (x i-y i) (S.image f)
  have hC : C.Nonempty := ⟨x i-y i,Finset.mem_insert_self _ _⟩
  let e := C.min' hC
  have heM : e∈C := Finset.min'_mem C hC
  have hratio (c : (I→ℕ)×ℕ) (hc : c∈S) : 0≤f c := by
    have ha := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hc).1
    obtain ⟨A,hA⟩ := ha
    have hp := (Finset.mem_filter.mp hc).2
    rw [← hA] at hp
    rw [← hA]
    exact div_nonneg (sub_nonneg.mpr (hf A)) (by positivity)
  have he : 0≤e := by
    rcases Finset.mem_insert.mp heM with h|h
    · rw [h]; linarith [hle i]
    · obtain ⟨c,hc,heq⟩ := Finset.mem_image.mp h
      rw [← heq]; exact hratio c hc
  have hbox : e≤x i-y i := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  let z : I→ℚ := fun j=>y j+(if j=i then e else 0)
  have hrow (a : I→ℕ) : rowValue z a=rowValue y a+e*(a i:ℚ) := by
    unfold rowValue z
    simp [add_mul,Finset.sum_add_distrib,Finset.sum_ite_eq']
  have hzF : feasible U z := by
    intro A
    rw [hrow]
    by_cases h : profile U A i=0
    · rw [h,Nat.cast_zero,mul_zero,add_zero]; exact hf A
    · let c := (profile U A,finrank K A)
      have hc : c∈S := Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ⟨A,rfl⟩,by change 0<profile U A i; omega⟩
      have hr := Finset.min'_le C (f c)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c,hc,rfl⟩))
      change e≤((finrank K A:ℚ)-rowValue y (profile U A))/(profile U A i:ℚ) at hr
      have hpos : 0<(profile U A i:ℚ) := by exact_mod_cast (show 0<profile U A i by omega)
      have hh := (le_div_iff₀ hpos).mp hr
      linarith
  refine ⟨z,?_,?_,hzF,?_⟩
  · intro j; unfold z; split <;> linarith
  · intro j; unfold z; split_ifs with h
    · subst j; linarith
    · linarith [hle j]
  · rcases Finset.mem_insert.mp heM with h|h
    · left; simp [z,h]
    · right
      obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp h
      obtain ⟨A,hA⟩ := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hc).1
      have hp : 0<profile U A i := by rw [← hA] at hc; exact (Finset.mem_filter.mp hc).2
      refine ⟨A,?_,hp⟩
      unfold tight
      rw [hrow]
      have hce' : ((finrank K A:ℚ)-rowValue y (profile U A))/(profile U A i:ℚ)=e := by
        rw [← hce,← hA]
      have hpos : (profile U A i:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hp)
      have hh := (div_eq_iff hpos).mp hce'
      linarith

/-- If a nonnegative real/rational packing violates all dimension tests
by at most a common additive ε, at most ε total rational weight need
be removed. The witness y≤x admits one actual tight test containing
positive-dimensional parts of every label whose weight was reduced. -/
theorem additive_slack_repair (U : I→Submodule K V) (x : I→ℚ) (ε : ℚ)
    (hx : ∀ i,0≤x i) (_hε : 0≤ε)
    (hslack : ∀ A : Submodule K V,rowValue x (profile U A)≤(finrank K A:ℚ)+ε) :
    ∃ y : I→ℚ,(∀ i,0≤y i) ∧ (∀ i,y i≤x i) ∧ feasible U y ∧
      (∑ i,x i)-ε≤∑ i,y i := by
  classical
  have hall (F : Finset I) : ∃ y : I→ℚ,(∀ i,0≤y i) ∧ (∀ i,y i≤x i) ∧ feasible U y ∧
      ∀ i∈F,y i=x i ∨ ∃ A : Submodule K V,tight U y A ∧ 0<profile U A i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨fun _=>0,fun _=>le_rfl,hx,fun A=>by simp [rowValue],by simp⟩
    | insert i F hi ih =>
      obtain ⟨y,hy,hbox,hf,hP⟩ := ih
      obtain ⟨z,hyz,hzx,hzf,hi⟩ := repair_one_coordinate U x y hy hbox hf i
      refine ⟨z,fun j=>(hy j).trans (hyz j),hzx,hzf,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi
      · rcases hP j hj with he|⟨A,hA,hp⟩
        · exact Or.inl (le_antisymm (hzx j) (he ▸ hyz j))
        · refine Or.inr ⟨A,?_,hp⟩
          unfold tight at hA ⊢
          apply le_antisymm (hzf A)
          rw [← hA]
          unfold rowValue
          exact Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right (hyz k) (by positivity))
  obtain ⟨y,hy,hbox,hf,hP⟩ := hall Finset.univ
  let F : Finset I := Finset.univ.filter (fun i=>y i<x i)
  have hA (F' : Finset I) (hF : F'⊆F) : ∃ A : Submodule K V,tight U y A ∧
      ∀ i∈F',0<profile U A i := by
    induction F' using Finset.induction_on with
    | empty => exact ⟨⊥,tight_bot U y,by simp⟩
    | insert i F' hi ih =>
      obtain ⟨A,hAt,hAp⟩ := ih (fun j hj=>hF (Finset.mem_insert_of_mem hj))
      have hlt := (Finset.mem_filter.mp (hF (Finset.mem_insert_self _ _))).2
      obtain ⟨B,hBt,hBp⟩ := (hP i (Finset.mem_univ _)).resolve_left (ne_of_lt hlt)
      refine ⟨A⊔B,tight_sup_nonnegative U y hy hf A B hAt hBt,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hBp.trans_le (profile_mono U le_sup_right _)
      · exact (hAp j hj).trans_le (profile_mono U le_sup_left _)
  obtain ⟨A,hAt,hAp⟩ := hA F (Finset.Subset.refl _)
  refine ⟨y,hy,hbox,hf,?_⟩
  have hbound : ∑ i,(x i-y i)≤rowValue x (profile U A)-rowValue y (profile U A) := by
    unfold rowValue
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← sub_mul]
    by_cases hi : i∈F
    · have h1 : (1:ℚ)≤profile U A i := by exact_mod_cast (hAp i hi)
      simpa using mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hbox i))
    · have he : y i=x i := le_antisymm (hbox i) (le_of_not_gt (fun hp=>hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)))
      rw [he,sub_self,zero_mul]
  rw [Finset.sum_sub_distrib,hAt] at hbound
  linarith [hslack A]

end DotExplore.Packing

end
