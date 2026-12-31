module
public import CommutingLifts.LieVerticesWordActual

/-!
# Switching the rooted combs gives a signed permutation action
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


structure Exchange (z : Sn n) (a b : Letter n) : Prop where
  first : z a = b
  second : z b = a
  square : z * z = 1
  ne : a ≠ b

namespace Exchange

variable (h : Exchange z a b)

include h in
theorem twice (x : Letter n) : z (z x) = x := by
  change (z * z) x = x
  rw [h.square];rfl

include h in
theorem twice_list (v : List (Letter n)) : (v.map z).map z = v := by
  rw [List.map_map, show (z ∘ z) = id from funext h.twice,List.map_id]

def turn (h : Exchange z a b) (i : Fork a b) : Fork a b :=
  ⟨i.y.map z,i.x.map z, by
    have p := ((List.perm_append_comm.trans i.all).map z).trans (list_perm z)
    rw [List.map_append,List.map_cons,List.map_cons,h.first,h.second] at p
    exact p⟩

theorem square_turn (i : Fork a b) : h.turn (h.turn i) = i := by
  exact Cut.ext (h.twice_list _) (h.twice_list _)

def perm (h : Exchange z a b) : Equiv.Perm (Fork a b) :=
  ⟨h.turn,h.turn,h.square_turn,h.square_turn⟩

theorem fixed (i : Fork a b) : h.turn i = i ↔ i.y = i.x.map z := by
  constructor
  · intro e
    exact (congrArg Cut.y e).symm
  · intro e
    exact Cut.ext (show i.y.map z = i.x by rw [e,h.twice_list]) e.symm

omit [CharP K 2] in
theorem signed (i : Fork a b) :
    subst z (i.vec K) = -(h.turn i).vec K := by
  change subst z (bracket (comb K (a :: i.x)) (comb K (b :: i.y))) =
    -bracket (comb K (a :: i.y.map z)) (comb K (b :: i.x.map z))
  rw [show ∀ x y : W K (Letter n), subst z (bracket x y) =
    bracket (subst z x) (subst z y) by intro x y; rw [bracket,map_sub,map_mul,map_mul];rfl,
    subst_comb,subst_comb,List.map_cons,List.map_cons,h.first,h.second,skew]

theorem unsigned (i : Fork a b) :
    subst z (i.vec K) = (h.turn i).vec K := by
  rw [h.signed,neg_eq_iff_add_eq_zero.mpr (Involution.twice (K := K) _)]

theorem weights {u : lie K n} (hu : act K _ _ z u = u) {f : Fork a b → K}
    (hf : ∑ i, f i • i.vec K = readLie K n u) (i : Fork a b) :
    f (h.turn i) = f i := by
  have he : ∑ j, f (h.turn j) • j.vec K = ∑ j, f j • j.vec K := by
    rw [hf, ← hu, read_action, ← hf, map_sum]
    apply Eq.trans (Equiv.sum_comp h.perm (fun j => f (h.turn j) • j.vec K)).symm
    refine sum_congr rfl fun j _ => ?_
    change f (h.turn (h.turn j)) • (h.turn j).vec K = _
    rw [h.square_turn,map_smul,h.unsigned]
  exact congrFun (Cut.unique (distinct n) he) i

end Exchange

end Word

end LieVertices

end
end CommutingLifts
