module
public import CommutingLifts.LieVerticesDadePower

/-!
# The local degrees of the whole tensor expression, in every ordering
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open Flags.Flat Flags.Flat.Shift

variable [Fintype G] {p : ℕ} [Fact p.Prime] (e : Source.Elementary G p)

open Space

def word (K : Type) [Field K] (p : ℕ) (l : List (Subgroup G)) : Space G K :=
  l.foldr (fun Q b => (factor K p Q).tensor b) (basic G K)

variable [CharP K p]

include e in
theorem word_model (l : List (Subgroup G)) (hl : l.Nodup) (proper : ∀ Q ∈ l, Q < ⊤) :
    (word K p l).Witness (degree p l.toFinset) := by
  induction l with
  | nil =>
    exact (start e.pgroup).same (fun V => by simp [degree])
  | cons Q l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    have hq := proper Q (by simp)
    have h := ih hd (fun U hu => proper U (List.mem_cons_of_mem _ hu))
    have u := Witness.product e.pgroup (factor_model (K := K) e hq) h
    apply u.same
    intro V
    simp only [degree,List.toFinset_cons,sum_insert (by simpa using hn : Q ∉ l.toFinset)]

include e in
theorem signed_word (l : List (Subgroup G)) (hl : l.Nodup) (hs : l.toFinset = factors p G) :
    (word K p l).Witness (fun V => (height p G : ℤ) - height p V + 1) := by
  have h := word_model (K := K) e l hl (fun Q hq =>
    (factor_iff e).mp (hs ▸ List.mem_toFinset.mpr hq))
  rw [hs] at h
  exact (h.shift 1).same (fun V => congrArg (· + 1) (all_degrees e V))

end Dade

end LieVertices

end
end CommutingLifts
