module
public import MultiOrbit.MultiOrbitMinimaxHeight
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit

/-- Finite-range monotone primary and reverse secondary values stabilize
on a single finite test set and every finite extension. -/
theorem stabilize_two_objectives {T : Type*} (α β : Finset T→ℝ)
    (A : Finset T) (hfα : (Set.range α).Finite)
    (hmono : ∀ E F,E⊆F→α E≤α F)
    (hfβ : ∀ E,(β '' {F : Finset T | E⊆F}).Finite)
    (hanti : ∀ E F,E⊆F→α E=α F→β F≤β E) :
    ∃ E, A⊆E ∧ ∀ F,E⊆F→α F=α E ∧ β F=β E := by
  classical
  have hfa : (α '' {F : Finset T | A⊆F}).Finite := hfα.subset (Set.image_subset_range _ _)
  obtain ⟨E0,hE0,hmax⟩ := hfa.exists_maximal (by exact ⟨α A,A,Finset.Subset.refl _,rfl⟩)
  obtain ⟨F0,hAF0,rfl⟩:=hE0
  have hα (F : Finset T) (hh : F0⊆F) : α F=α F0 := by
    apply le_antisymm _ (hmono F0 F hh)
    have ht : α F∈α '' {F : Finset T | A⊆F} := ⟨F,hAF0.trans hh,rfl⟩
    exact hmax ht (hmono F0 F hh)
  obtain ⟨E1,hE1,hmin⟩ := (hfβ F0).exists_minimal
    (by exact ⟨β F0,F0,Finset.Subset.refl _,rfl⟩)
  obtain ⟨F1,hF01,rfl⟩:=hE1
  refine ⟨F1,hAF0.trans hF01,fun F hF=>?_⟩
  have h1:=hα F1 hF01
  have h2:=hα F (hF01.trans hF)
  have ha : α F=α F1 := h2.trans h1.symm
  refine ⟨ha,le_antisymm (hanti F1 F hF ha.symm) ?_⟩
  have ht : β F∈β '' {F : Finset T | F0⊆F} := ⟨F,hF01.trans hF,rfl⟩
  exact hmin ht (hanti F1 F hF ha.symm)

/-- Only the finite probability simplex on an already fixed chain needs
compactness. The tests themselves may form an arbitrary infinite type. -/
theorem finite_simplex_fip {I T : Type*} [Fintype I]
    (M : T→I→ℝ) (v : I→ℝ) (α β : ℝ)
    (h : ∀ E : Finset T,∃ p : I→ℝ,(∀ i,0≤p i) ∧ (∑ i,p i=1) ∧
      (∑ i,p i*v i=β) ∧ ∀ t∈E,∑ i,p i*M t i≤α) :
    ∃ p : I→ℝ,(∀ i,0≤p i) ∧ (∑ i,p i=1) ∧
      (∑ i,p i*v i=β) ∧ ∀ t,∑ i,p i*M t i≤α := by
  classical
  let P : Set (I→ℝ) := {p | (∀ i,0≤p i) ∧ ∑ i,p i=1}
  let S : Set (I→ℝ) := P ∩ {p | ∑ i,p i*v i=β}
  let C (t : T) : Set (I→ℝ) := {p | ∑ i,p i*M t i≤α}
  have hPc : IsClosed P := by
    have he : P=(⋂ i,{p : I→ℝ | 0≤p i})∩{p | ∑ i,p i=1} := by
      ext p
      simp [P]
    rw [he]
    exact (isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hPb : P⊆ Set.Icc (0 : I→ℝ) 1 := by
    intro p hp
    refine ⟨hp.1,fun i=>?_⟩
    have hh:=Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>hp.1 j) (Finset.mem_univ i)
    rw [hp.2] at hh
    exact hh
  have hS : IsCompact S := (isCompact_Icc.of_isClosed_subset hPc hPb).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hC (t : T) : IsClosed (C t) := isClosed_le (by fun_prop) continuous_const
  have hf (E : Finset T) : (S∩⋂ t∈E,C t).Nonempty := by
    obtain ⟨p,hp,hn,he,ht⟩:=h E
    exact ⟨p,⟨⟨⟨hp,hn⟩,he⟩,by simpa [C] using ht⟩⟩
  obtain ⟨p,hp,hx⟩:=hS.inter_iInter_nonempty C hC hf
  exact ⟨p,hp.1.1,hp.1.2,hp.2,by simpa [C] using hx⟩

end DotExplore.MultiOrbit

end
