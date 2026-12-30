import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic

/-! Column ranks and one basis for every cost cutoff. No genericity,
distinctness of costs or absence of loops is required. -/

noncomputable section
namespace FlagRecovery.Probe.Columns
open Finset Submodule Module

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
   (v : ι → V)

def space (S : Finset ι) := span ℝ (v '' (S : Set ι))
def rk (S : Finset ι) := finrank ℝ (space v S)

omit [FiniteDimensional ℝ V] in
theorem mono_space {S T : Finset ι} (h : S ⊆ T) : space v S ≤ space v T :=
  span_mono (Set.image_mono (Finset.coe_subset.mpr h))

theorem mono {S T : Finset ι} (h : S ⊆ T) : rk v S ≤ rk v T :=
  Submodule.finrank_mono (mono_space v h)

omit [FiniteDimensional ℝ V] in
theorem rank_bound (S : Finset ι) : rk v S ≤ S.card := by
  classical
  unfold rk space
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card (R := ℝ) _).trans card_image_le

variable [DecidableEq ι]

theorem rank_union (S T : Finset ι) : rk v (S ∪ T) ≤ rk v S + rk v T := by
  have eq : space v (S ∪ T) = space v S ⊔ space v T := by
    rw [space, coe_union, Set.image_union, span_union]; rfl
  unfold rk
  rw [eq, ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

theorem subset_free {S T : Finset ι} (h : S ⊆ T) (ht : rk v T = T.card) :
    rk v S = S.card := by
  have b := rank_union v (T \ S) S
  rw [Finset.sdiff_union_of_subset h, ht] at b
  have a := rank_bound v (T \ S)
  rw [card_sdiff_of_subset h] at a
  have d := card_le_card h
  have e := rank_bound v S
  omega

theorem add_rank (x : ι) (S : Finset ι) :
    rk v (insert x S) ≤ rk v S + 1 := by
  have h := rank_union v {x} S
  have a := rank_bound v {x}
  rw [singleton_union] at h
  rw [card_singleton] at a
  omega

omit [FiniteDimensional ℝ V] in
theorem insert_space {S T : Finset ι} (e : space v S = space v T) (x : ι) :
    space v (insert x S) = space v (insert x T) := by
  unfold space at *
  rw [coe_insert, coe_insert, Set.image_insert_eq, Set.image_insert_eq,
    span_insert, span_insert, e]

def cut (w : ι → ℝ) (S : Finset ι) (t : ℝ) := S.filter fun i => w i ≤ t

/-- Select a basis by adjoining columns in nondecreasing order.
The last identity holds at all thresholds including ties. -/
theorem greedy (w : ι → ℝ) (S : Finset ι) :
    ∃ G ⊆ S, rk v G = G.card ∧ space v G = space v S ∧
      ∀ t, space v (cut w G t) = space v (cut w S t) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅,Subset.rfl,Nat.eq_zero_of_le_zero (rank_bound v _),rfl,fun _ => rfl⟩
    obtain ⟨x,hx,top⟩ := exists_max_image S w hs
    let T := S.erase x
    have ts : T ⊂ S := erase_ssubset hx
    obtain ⟨G,sub,g,e,f⟩ := ih T ts
    have st : insert x T = S := insert_erase hx
    have eq : rk v T = G.card := by rw [← g,rk,rk,e]
    have small : ∀ t < w x, cut w S t = cut w T t := by
      intro t low
      rw [← st, cut, filter_insert, if_neg low.not_ge]; rfl
    have high : ∀ t, w x ≤ t → ∀ U ⊆ S, cut w U t = U := by
      intro t ht U hU
      exact filter_true_of_mem fun u hu => (top _ (hU hu)).trans ht
    by_cases keep : rk v S ≤ rk v T
    · have b := e.trans (Submodule.eq_of_le_of_finrank_le (mono_space v ts.1) keep)
      have gs := sub.trans ts.1
      refine ⟨G,gs,g,b,?_⟩
      intro t
      rcases lt_or_ge t (w x) with h|h
      · rw [small t h]; exact f t
      rw [high t h _ gs, high t h _ Subset.rfl,b]
    have gs := insert_subset hx (sub.trans ts.1)
    have a := add_rank v x T
    rw [st] at a
    have b := insert_space v e x
    rw [st] at b
    refine ⟨insert x G,gs,?_,b,?_⟩
    · have out : x ∉ G := fun h => notMem_erase _ _ (sub h)
      rw [card_insert_of_notMem out, rk, b, ← rk]
      omega
    intro t
    rcases lt_or_ge t (w x) with h|h
    · rw [small t h,cut,filter_insert,if_neg h.not_ge]
      exact f t
    rw [high t h _ gs,high t h _ Subset.rfl,b]

end FlagRecovery.Probe.Columns
