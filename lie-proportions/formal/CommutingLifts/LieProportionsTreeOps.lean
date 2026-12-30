module
public import CommutingLifts.LieProportionsDynkin
public import CommutingLifts.LieProportionsSlots

/-!
# Realization of every plain and commutator column inside the symmetric group algebra
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Necklaces.Tree

open Place Split

variable {K A : Type} [Field K] {n k : ℕ}

abbrev Generating (K : Type) [Field K] (n : ℕ) :=
  (i : Fin n) → Regular K (i.val + 1)

def deg : Tree (Fin n) → ℕ
  | leaf i => i.val+1
  | node s t => s.deg + t.deg

theorem deg_word (t : Tree (Fin n)) :
    t.deg = (t.word.map (fun i => i.val+1)).sum := by
  induction t with
  | leaf => simp [deg,word]
  | node s t hs ht => rw [deg,hs,ht,word,List.map_append,List.sum_append]

theorem deg_canon (c : Neck n) : (canonical c).deg = n := by
  rw [deg_word,word_canon,degree_list]
  exact c.property.symm

def raw (a : Generating K n) : (t : Tree (Fin n)) → Regular K t.deg
  | leaf i => a i
  | node s t => splice (raw a s) (raw a t)

def br (a : Generating K n) : (t : Tree (Fin n)) → Regular K t.deg
  | leaf i => a i
  | node s t => alt (br a s) (br a t)

theorem raw_br {a : Generating K n} (ha : ∀ i, IsIdempotentElem (a i)) (t : Tree (Fin n)) :
    raw a t * br a t = br a t := by
  induction t with
  | leaf i => exact (ha i).eq
  | node s t hs ht => exact splice_alt hs ht

theorem br_lie {a : Generating K n} (ha : ∀ i, a i ∈ principal (dyn K (i.val+1)))
    (t : Tree (Fin n)) : br a t ∈ principal (dyn K t.deg) := by
  induction t with
  | leaf i => exact ha i
  | node s t hs ht => exact alt_lie hs ht

def castOp (r : (t : Tree (Fin n)) → Regular K t.deg) (t : Tree (Fin n))
    {k : ℕ} (h : t.deg = k) : Regular K k := h ▸ r t

def plainColumn (a : Generating K n) (c : Neck n) : Regular K n :=
  castOp (raw a) (canonical c) (deg_canon c)

def lieColumn (a : Generating K n) (c : Neck n) : Regular K n :=
  castOp (br a) (canonical c) (deg_canon c)

theorem fixes {a : Generating K n} (ha : ∀ i, IsIdempotentElem (a i)) (c : Neck n) :
    plainColumn a c * lieColumn a c = lieColumn a c := by
  suffices h : ∀ (t : Tree (Fin n)) {k : ℕ} (e : t.deg = k),
      castOp (raw a) t e * castOp (br a) t e = castOp (br a) t e from h _ _
  rintro t k rfl
  exact raw_br ha t

theorem belongs {a : Generating K n} (ha : ∀ i, a i ∈ principal (dyn K (i.val+1)))
    (c : Neck n) : lieColumn a c ∈ principal (dyn K n) := by
  suffices h : ∀ (t : Tree (Fin n)) {k : ℕ} (e : t.deg = k),
      castOp (br a) t e ∈ principal (dyn K k) from h _ _
  rintro t k rfl
  exact br_lie ha t

end Necklaces.Tree

end LieProportions

end
end CommutingLifts
