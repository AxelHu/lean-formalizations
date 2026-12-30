module
public import CommutingLifts.LieProportionsPaired

/-!
# From independent free words to the separating relations on the regular module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Necklaces.Tree

open Place Split Submodule

variable {K A C : Type} [Field K] [Ring C] [Algebra K C] {n : ℕ}
    {B : Fin n → Type} [∀ i, Fintype (B i)]

theorem separate_pairs {z : Tags B → C} (hp : LinearIndependent K (expression z))
    (u v : Neck n → C) (h : ∀ c, (u c, v c) ∈ paired K z (canonical c))
    (hv : ∑ c, v c = 0) : ∀ c, u c = 0 := by
  have he (c : Neck n) := (mem_span_range_iff_exists_fun K).mp (h c)
  choose r hr using he
  have hc (c : Neck n) : (∑ x, r c x • brackets z (canonical c) x) = v c := by
    have e := congrArg Prod.snd (hr c)
    rw [Prod.snd_sum] at e
    exact e
  let g : Decoration B → K := fun y => r y.1 y.2
  have hz : (∑ y : Decoration B, g y • commuted z y) = 0 := by
    rw [Fintype.sum_sigma]
    exact (sum_congr rfl (fun c _ => hc c)).trans hv
  have hzero := Fintype.linearIndependent_iff.mp (bracket_independent hp) g hz
  intro c
  have rz (x : Assign B (canonical c)) : r c x = 0 := hzero ⟨c,x⟩
  have e := hr c
  simp only [rz,zero_smul,sum_const_zero] at e
  exact congrArg Prod.fst e.symm

theorem label_relations {a : Generating K n} {z : Tags B → Words K A}
    (h : Spans a z) (hp : LinearIndependent K (expression z)) (w : Fin n ↪ A) :
    Separates (plainColumn a) (lieColumn a) := by
  intro r hr c
  have he := separate_pairs hp _ _ (fun j => paired_column h j w (r j))
    (by rw [← map_sum,hr,map_zero]) c
  exact put_injective w.injective (he.trans (map_zero _).symm)

end Necklaces.Tree

end LieProportions

end
end CommutingLifts
