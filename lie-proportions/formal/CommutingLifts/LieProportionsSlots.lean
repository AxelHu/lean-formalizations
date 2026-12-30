module
public import CommutingLifts.LieProportionsIndependent
public import CommutingLifts.LieProportionsChains

/-!
# The number of decorated Lyndon terms is the unnormalized retained mass
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Generators

open Series Necklaces Tree

abbrev Slot (m p n : ℕ) (i : Fin n) := Chain m p i.val

theorem slot_mass (m p n : ℕ) (c : Neck n) :
    (Fintype.card (Assign (Slot m p n) (canonical c)) : ℝ) =
      mass (generator m p) c.val.val.2 := by
  rw [card_slots, word_canon, ← mass_list, Nat.cast_list_prod,List.map_map]
  have he : (fun i : Fin n => (Fintype.card (Slot m p n i) : ℝ)) =
      fun i : Fin n => generator m p i.val := funext fun i => chain_card m p _
  exact congrArg List.prod (congrArg (fun f => (string c.val.val).map f) he)

theorem count (m p n : ℕ) :
    (Fintype.card (Decoration (Slot m p n)) : ℝ) = kept (generator m p) n := by
  rw [Fintype.card_sigma, Nat.cast_sum, kept_neck]
  exact sum_congr rfl fun c _ => slot_mass m p n c

end Generators

end LieProportions

end
end CommutingLifts
