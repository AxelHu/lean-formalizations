module
public import CommutingLifts.LieVerticesWordSwitch

/-!
# Extracting the fixed rooted pairs up to an actual trace in the Lie ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin Actual

variable {n : ℕ} {a b : Letter n} {z : Sn n}
    {K : Type} [Field K] [CharP K 2]


namespace Exchange
open Involution

variable (h : Exchange z a b)

theorem trace_sum (hn : 1 ≤ n) (f : Fork a b → K) (hf : ∀ i, f (h.turn i) = f i)
    (s : Finset (Fork a b)) (hs : ∀ i ∈ s, h.turn i ∈ s)
    (hf0 : ∀ i ∈ s, h.turn i ≠ i) :
    ∃ v : lie K n, (∑ i ∈ s, f i • i.vec K) = readLie K n (delta K _ z v) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨0,by rw [sum_empty,map_zero,map_zero]⟩
    have hj := mem_erase.mpr ⟨hf0 i hi,hs i hi⟩
    let r := (s.erase i).erase (h.turn i)
    have hrs : r ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
    have hr (j : Fork a b) (hj : j ∈ r) : h.turn j ∈ r := by
      obtain ⟨h1,h2⟩ := mem_erase.mp hj
      obtain ⟨h3,h4⟩ := mem_erase.mp h2
      refine mem_erase.mpr ⟨fun e => h3 (h.perm.injective e),
        mem_erase.mpr ⟨?_,hs _ h4⟩⟩
      intro e
      apply h1
      rw [← e, h.square_turn]
    obtain ⟨v,hv⟩ := ih r hrs hr (fun j hj => hf0 j (hrs.1 hj))
    obtain ⟨x,hx⟩ := fork_mem (K := K) hn i
    refine ⟨v + f i • x,?_⟩
    rw [← sum_erase_add _ _ hi, ← sum_erase_add _ _ hj,hf, hv,map_add,map_add,
      map_smul,map_smul]
    change _ = _ + f i • readLie K n (x + act K _ _ z x)
    rw [map_add,read_action,hx,h.unsigned,smul_add,add_assoc,add_comm (f i • (h.turn i).vec K)]

theorem fixed_sum (hn : 1 ≤ n) {u : lie K n} (hu : act K _ _ z u = u) :
    ∃ (f : Fork a b → K) (v : lie K n),
      readLie K n u = (∑ i with h.turn i = i, f i • i.vec K) +
        readLie K n (delta K _ z v) := by
  obtain ⟨f,hf⟩ := expand hn h.ne u
  have hc (i : Fork a b) (hi : i ∈ univ.filter fun j => ¬ h.turn j = j) :
      h.turn i ∈ univ.filter fun j => ¬ h.turn j = j :=
    mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hi).2 (h.perm.injective he)⟩
  obtain ⟨v,hv⟩ := h.trace_sum hn f (h.weights hu hf) _ hc
    (fun j hj => (mem_filter.mp hj).2)
  refine ⟨f,v,?_⟩
  rw [← hv, sum_filter_add_sum_filter_not, hf]

end Exchange

end Word

end LieVertices

end
end CommutingLifts
