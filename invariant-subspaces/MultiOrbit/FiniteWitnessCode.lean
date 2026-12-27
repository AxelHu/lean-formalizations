module
public import MultiOrbit.MultiOrbitGameFiniteValues

@[expose] public section

open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
variable {T S Z R : Type*} [Fintype Z] [Nonempty R] [Nonempty S]

/-- Explicit finite code certificate strengthening finite range. -/
theorem finite_coded_game_value_certificate
    (f : T→S→ℝ) (v : S→ℝ) (test : Finset T→Finset T)
    (g : (E : Finset T)→OptimalGame f v (test E))
    (key : S→Z) (value : R→ℝ) (pot : Z→ℝ)
    (hinj : ∀ E,Set.InjOn key (↑(g E).q.support))
    (hpay : ∀ E t,t∈test E→∀ x∈(g E).q.support,∃ r,value r=f t x)
    (hpot : ∀ E x,x∈(g E).q.support→v x=pot (key x)) :
    ∃ code : Finset T→(Finset Z×Finset (Z→R)),
      ∀ E F,code E=code F→((g E).α,(g E).β)=((g F).α,(g F).β) := by
  classical
  let slots (E : Finset T):=(g E).q.support.image key
  let decode (E : Finset T) (z : Z) : S:=
    if h : ∃ x∈(g E).q.support,key x=z then Classical.choose h else Classical.choice inferInstance
  have hdec (E : Finset T) (z : Z) (hz : z∈slots E) :
      decode E z∈(g E).q.support ∧ key (decode E z)=z := by
    have he : ∃ x∈(g E).q.support,key x=z:=Finset.mem_image.mp hz
    simp only [decode,dite_eq_left he]
    exact Classical.choose_spec he
  have hdec' (E : Finset T) (x : S) (hx : x∈(g E).q.support) : decode E (key x)=x := by
    have hh:=hdec E (key x) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    exact hinj E hh.1 hx hh.2
  let row (E : Finset T) (t : T) (z : Z):R:=
    if ht : t∈test E then
      if hz : z∈slots E then Classical.choose (hpay E t ht (decode E z) (hdec E z hz).1)
        else Classical.choice inferInstance
      else Classical.choice inferInstance
  have hrow (E : Finset T) (t : T) (ht : t∈test E) (z : Z) (hz : z∈slots E) :
      value (row E t z)=f t (decode E z) := by
    simp only [row,dite_eq_left ht,dite_eq_left hz]
    exact Classical.choose_spec (hpay E t ht (decode E z) (hdec E z hz).1)
  let code (E : Finset T) : Finset Z×Finset (Z→R):=(slots E,(test E).image (row E))
  have transfer (E F : Finset T) (he : code E=code F) :
      ∃ r : S→₀ℝ,PrimalOn f (test E) (g F).α r ∧ lawExpect v r=(g F).β := by
    have hs : slots E=slots F:=congrArg Prod.fst he
    have hr : (test E).image (row E)=(test F).image (row F):=congrArg Prod.snd he
    let m : S→S:=decode E∘key
    let r:=(g F).q.mapDomain m
    refine ⟨r,⟨isLaw_map _ _ (g F).primal.1,fun t ht=>?_⟩,?_⟩
    · have hrowt : row E t∈(test F).image (row F) := by rw [←hr]; exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
      obtain ⟨u,hu,heu⟩:=Finset.mem_image.mp hrowt
      rw [expect_map]
      have hEq : lawExpect (f t∘m) (g F).q=lawExpect (f u) (g F).q := by
        apply expect_eq_on_support
        intro x hx
        have hslotF: key x∈slots F:=Finset.mem_image.mpr ⟨x,hx,rfl⟩
        have hslotE : key x∈slots E := hs.symm ▸ hslotF
        change f t (decode E (key x))=f u x
        rw [←hrow E t ht _ hslotE,←heu,hrow F u hu _ hslotF,hdec' F x hx]
      rw [hEq]
      exact (g F).primal.2 u hu
    · rw [expect_map,←(g F).potential]
      apply expect_eq_on_support
      intro x hx
      have hslotF : key x∈slots F:=Finset.mem_image.mpr ⟨x,hx,rfl⟩
      have hslotE : key x∈slots E := hs.symm ▸ hslotF
      have hde:=hdec E (key x) hslotE
      change v (decode E (key x))=v x
      rw [hpot E _ hde.1,hde.2,hpot F x hx]
  have heq (E F : Finset T) (he : code E=code F) :
      ((g E).α,(g E).β)=((g F).α,(g F).β) := by
    obtain ⟨r,hr,hv⟩:=transfer E F he
    obtain ⟨s,hs,hvs⟩:=transfer F E he.symm
    have ha : (g E).α=(g F).α:=le_antisymm
      (game_weak_duality f (test E) _ _ _ _ (g E).dual hr)
      (game_weak_duality f (test F) _ _ _ _ (g F).dual hs)
    refine Prod.ext ha (le_antisymm ?_ ?_)
    · rw [←hvs]
      exact (g F).optimal s (ha ▸ hs)
    · rw [←hv]
      exact (g E).optimal r (ha.symm ▸ hr)
  exact ⟨code,heq⟩

end DotExplore.MultiOrbit

end
