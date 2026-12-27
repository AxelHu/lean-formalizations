module
public import MultiOrbit.MultiOrbitMatrixGame

@[expose] public section

open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
variable {I S : Type*} [Fintype I] [Nonempty I] [Nonempty S]

/-- An actual dominant subset with finite payoff profiles suffices for a
finite saddle representation, even if the original minimizer set is infinite. -/
theorem finite_profile_saddle (f : I→S→ℝ) (D : Set S)
    (hd : ∀ x,∃ y∈D,∀ i,f i y≤f i x)
    (hfin : ((fun x i=>f i x) '' D).Finite) :
    ∃ (p : I→ℝ) (n : ℕ) (h : Fin n→S) (q : Fin n→ℝ) (α : ℝ),
      (∀ i,0≤p i) ∧ (∑ i,p i=1) ∧
      (∀ j,0≤q j) ∧ (∑ j,q j=1) ∧
      (∀ x,α≤∑ i,p i*f i x) ∧ (∀ i,∑ j,q j*f i (h j)≤α) := by
  classical
  let P:= (fun x i=>f i x) '' D
  let J:=↥P
  let : Fintype J:=hfin.fintype
  have hJ : Nonempty J := by
    obtain ⟨y,hy,_⟩:=hd (Classical.choice inferInstance)
    exact ⟨⟨fun i=>f i y,⟨y,hy,rfl⟩⟩⟩
  let pick (j : J) : S:=Classical.choose j.property
  have hpick (j : J) : (fun i=>f i (pick j))=j.val :=
    (Classical.choose_spec j.property).2
  obtain ⟨p,q,α,hp,hnp,hq,hnq,hlo,hhi⟩:=finite_matrix_game (fun i j=>f i (pick j))
  let e:=Fintype.equivFin J
  refine ⟨p,Fintype.card J,fun j=>pick (e.symm j),fun j=>q (e.symm j),α,hp,hnp,
    fun j=>hq _,?_,?_,?_⟩
  · rw [←hnq]
    exact Fintype.sum_equiv e.symm _ _ fun j=>rfl
  · intro x
    obtain ⟨y,hy,hdom⟩:=hd x
    let j : J:=⟨fun i=>f i y,⟨y,hy,rfl⟩⟩
    calc
      α≤∑ i,p i*f i (pick j) := hlo j
      _=∑ i,p i*f i y := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show f i (pick j)=f i y from congrFun (hpick j) i]
      _≤∑ i,p i*f i x :=
        Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hdom i) (hp i)
  · intro i
    have he : ∑ j : Fin (Fintype.card J),q (e.symm j)*f i (pick (e.symm j))=
        ∑ j : J,q j*f i (pick j) :=
      Fintype.sum_equiv e.symm _ _ fun j=>rfl
    rw [he]
    exact hhi i

end DotExplore.MultiOrbit

end
