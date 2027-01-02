module
public import CantorModuli.Arbitrary
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A set of pivot coordinates in an arbitrary field

A minimal family of separating coordinates supplies individual unit
vectors upon projection. The argument also works for the zero space.
-/

@[expose] public section
namespace CantorModuli.Tree

open scoped Classical
open Finset Module
variable {I K : Type*} [Fintype I] [Field K]

theorem pivots (U : Submodule K (I → K)) :
    ∃ s : Finset I, finrank K U ≤ s.card ∧
      ∀ j ∈ s, ∃ u ∈ U, u j = 1 ∧ ∀ i ∈ s, i ≠ j → u i = 0 := by
  let sep (s : Finset I) := ∀ u ∈ U, (∀ i ∈ s, u i = 0) → u = 0
  let sets := univ.filter sep
  have nonempty : sets.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro u _ hu
    exact funext fun i => hu i (mem_univ _)
  obtain ⟨s,hs,hm⟩ := sets.exists_min_image card nonempty
  have good : sep s := (mem_filter.mp hs).2
  let project : U →ₗ[K] (↥s → K) :=
    { toFun := fun u i => u.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective project := by
    intro u v he
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply good _ (u-v).property
    intro i hi
    exact sub_eq_zero.mpr (congrFun he ⟨i,hi⟩)
  refine ⟨s,?_,?_⟩
  · simpa only [finrank_pi,Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective inj
  intro j hj
  have bad : ¬ sep (s.erase j) := by
    intro hh
    have h := hm _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
    exact (card_erase_lt_of_mem hj).not_ge h
  simp only [sep] at bad
  push Not at bad
  obtain ⟨u,hu,hz,hn⟩ := bad
  have nz : u j ≠ 0 := by
    intro he
    apply hn (good _ hu _)
    intro i hi
    by_cases hi' : i = j
    · exact hi' ▸ he
    exact hz _ (mem_erase.mpr ⟨hi',hi⟩)
  refine ⟨(u j)⁻¹ • u,U.smul_mem _ hu,?_,?_⟩
  · exact inv_mul_cancel₀ nz
  intro i hi hij
  simp only [Pi.smul_apply,hz _ (mem_erase.mpr ⟨hij,hi⟩),smul_zero]

noncomputable def pad (K : Type*) [Field K] (s : Finset I) :
    (↥s → K) →ₗ[K] (I → K) where
  toFun v i := if h : i ∈ s then v ⟨i,h⟩ else 0
  map_add' u v := by ext i; by_cases hi : i ∈ s <;> simp [hi]
  map_smul' a v := by ext i; by_cases hi : i ∈ s <;> simp [hi]

theorem supported (U : Submodule K (I → K)) (s : Finset I)
    (h : ∀ u, (∀ i ∉ s, u i = 0) → u ∈ U) :
    s.card ≤ finrank K U := by
  have hs : ∀ v, pad K s v ∈ U := by
    intro v
    apply h
    intro i hi
    simp [pad,hi]
  let z := (pad K s).codRestrict U hs
  have inj : Function.Injective z := by
    intro v w hw
    funext i
    have he : pad K s v i.val = pad K s w i.val := congrFun (congrArg Subtype.val hw) i.val
    simpa [pad,i.property] using he
  simpa only [finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

end CantorModuli.Tree
