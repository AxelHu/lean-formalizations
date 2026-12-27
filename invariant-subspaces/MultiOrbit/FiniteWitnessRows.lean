module
public import MultiOrbit.FiniteWitnessCode

@[expose] public section

open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
variable {S T Z R : Type*} [Nonempty S] [Fintype Z] [Fintype R] [Nonempty R]

/-- A bounded set of rows suffices to test every law supported on the
union of the two-stage optimal supports of a finite game. -/
theorem finite_witness_rows
    (f : T→S→ℝ) (v : S→ℝ) (E : Finset T) (α β : ℝ)
    (key : S→Z) (value : R→ℝ)
    (hunique : ∀ r s,PrimalOn f E α r→PrimalOn f E α s→
      lawExpect v r=β→lawExpect v s=β→∀ x y,0<r x→0<s y→key x=key y→x=y)
    (hpay : ∀ r,PrimalOn f E α r→lawExpect v r=β→
      ∀ x,0<r x→∀ t,∃ z,value z=f t x) :
    ∃ J : Finset T,J.card≤(Fintype.card R)^(Fintype.card Z) ∧
      ∀ r,PrimalOn f E α r→lawExpect v r=β→
        (∀ t∈J,lawExpect (f t) r≤α)→IsPrimal f α r := by
  classical
  let L : Set S:={x|∃ r : S→₀ℝ,PrimalOn f E α r∧lawExpect v r=β∧0<r x}
  have hinj : Set.InjOn key L := by
    intro x hx y hy he
    obtain ⟨r,hr,hvr,hxr⟩:=hx
    obtain ⟨s,hs,hvs,hys⟩:=hy
    exact hunique r s hr hs hvr hvs x y hxr hys he
  let decode (z : Z) : S:=
    if h : ∃ x∈L,key x=z then Classical.choose h else Classical.choice inferInstance
  have hdecode (z : Z) (hz : ∃ x∈L,key x=z) : decode z∈L ∧ key (decode z)=z := by
    simp only [decode,dite_eq_left hz]
    exact Classical.choose_spec hz
  have hdecode' (x : S) (hx : x∈L) : decode (key x)=x := by
    have hh:=hdecode (key x) ⟨x,hx,rfl⟩
    exact hinj hh.1 hx hh.2
  have hp (t : T) (x : S) (hx : x∈L) : ∃ z,value z=f t x := by
    obtain ⟨r,hr,hv,hpos⟩:=hx
    exact hpay r hr hv x hpos t
  let row (t : T) (z : Z) : R:=
    if hz : ∃ x∈L,key x=z then Classical.choose (hp t (decode z) (hdecode z hz).1)
      else Classical.choice inferInstance
  have hrow (t : T) (x : S) (hx : x∈L) : value (row t (key x))=f t x := by
    have hz : ∃ y∈L,key y=key x := ⟨x,hx,rfl⟩
    simp only [row,dite_eq_left hz]
    rw [Classical.choose_spec (hp t (decode (key x)) (hdecode (key x) hz).1),hdecode' x hx]
  let C : Finset (Z→R):=Finset.univ.filter (fun z=>∃ t,row t=z)
  let pick (z : C) : T:=Classical.choose ((Finset.mem_filter.mp z.property).2)
  have hpick (z : C) : row (pick z)=z.val:=Classical.choose_spec ((Finset.mem_filter.mp z.property).2)
  let J : Finset T:=Finset.univ.image pick
  have hcard : J.card≤(Fintype.card R)^(Fintype.card Z) := by
    calc
      J.card≤(Finset.univ : Finset ↥C).card:=Finset.card_image_le
      _=C.card:=by simp
      _≤(Finset.univ : Finset (Z→R)).card:=Finset.card_filter_le _ _
      _=_:=by simp
  refine ⟨J,hcard,fun r hr hvr hJ=>⟨hr.1,fun t=>?_⟩⟩
  let z : C:=⟨row t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,rfl⟩⟩
  have ht : pick z∈J := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have he : lawExpect (f t) r=lawExpect (f (pick z)) r := by
    apply expect_eq_on_support
    intro x hx
    have hpos : 0<r x:=lt_of_le_of_ne (hr.1.1 x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have hL : x∈L := ⟨r,hr,hvr,hpos⟩
    rw [←hrow t x hL,←hrow (pick z) x hL]
    rw [hpick z]
  rw [he]
  exact hJ _ ht

end DotExplore.MultiOrbit

end
