import SharpPrimitive
import SharpStitch

/-!
## Reversal inside an excursion

A first-return word for q becomes a first-return word for pointwise q⁻¹
after reversal of its letters. The proof works in a noncommutative group.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape
open Address

variable {I G : Type*} [Group G] {q : I → G}

def flipIndex (n i : ℕ) := if i < n then n-1-i else i

theorem flip_twice (n : ℕ) : Function.Involutive (flipIndex n) := by
  intro i
  simp only [flipIndex]
  split_ifs <;> omega

def flipPrefix (n : ℕ) (x : ℕ → I) (i : ℕ) := x (flipIndex n i)

theorem flip_involutive (n : ℕ) : Function.Involutive (flipPrefix (I := I) n) := by
  intro x
  exact funext fun i => congrArg x (flip_twice n i)

theorem flip_read (n : ℕ) (x : ℕ → I) :
    readWord (flipPrefix n x) n = (readWord x n).reverse := by
  apply List.ext_getElem
  · simp [read_length]
  · intro i hi hj
    rw [read_length] at hi
    simp only [readWord,List.getElem_ofFn,List.getElem_reverse,List.length_ofFn,flipPrefix,
      flipIndex,if_pos hi]

theorem state_flip (q : I → G) (u : List I) : state q⁻¹ u.reverse = (state q u)⁻¹ := by
  induction u with
  | nil => simp [state]
  | cons i u ih =>
    rw [List.reverse_cons,state_append,ih,show i::u = [i] ++ u from rfl,state_append]
    simp [state]

variable [MeasurableSpace I] [TopologicalSpace I] {p : Measure I}

def reverseLoop (u : Loop p q) : Loop p q⁻¹ :=
  ⟨u.val.reverse,by simpa using u.property.1,
    fun i hi => u.property.2.1 i (List.mem_reverse.mp hi),
    by rw [state_flip,u.property.2.2,inv_one]⟩

theorem primitive_flip {u : Loop p q} (h : Primitive u) : Primitive (reverseLoop u) := by
  intro a b eq ne e
  change u.val.reverse = a ++ b at eq
  have e' : u.val = b.reverse ++ a.reverse := by
    rw [← List.reverse_append,← eq,List.reverse_reverse]
  have aeq : state q a.reverse = 1 := by
    have z := state_flip q⁻¹ a
    rwa [inv_inv,e,inv_one] at z
  by_contra nb
  have beq := u.property.2.2
  rw [e',state_append,aeq,one_mul] at beq
  have emp := h b.reverse a.reverse e' (by simpa using nb) beq
  exact ne (by simpa using emp)

theorem first_flip {x : ℕ → I} {n : ℕ}
    (good : ∃ y : Loop p q, y.val = readWord x (firstReturn q x))
    (time : firstReturn q x = n) : firstReturn q⁻¹ (flipPrefix n x) = n := by
  obtain ⟨u,e⟩ := good
  have simple := primitive_flip (first_primitive (u := u) e.symm)
  rw [time] at e
  have len : (reverseLoop u).val.length = n := by simp [reverseLoop,e,read_length]
  have read : readWord (flipPrefix n x) (reverseLoop u).val.length = (reverseLoop u).val := by
    rw [len,flip_read,← e]
    rfl
  exact (primitive_after simple read).trans len

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
