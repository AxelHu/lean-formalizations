module
public import CommutingLifts.LieVerticesRootMate

/-!
# Counting surviving flags after a lattice cut
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

namespace Complement

variable {D : Type} [Lattice D] [Fintype D] {l z r : D}

scoped instance finite : Fintype (Complement l z r) :=
  inferInstanceAs (Fintype {y : D // y ⊔ z = r ∧ y ⊓ z = l})

theorem count (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)
    (A : ∀ y : Complement l z r, Rule l y.val)
    (B : ∀ y : Complement l z r, Rule y.val r) {m n : ℕ}
    (ha : ∀ y, Fintype.card (A y).cells = m)
    (hb : ∀ y, Fintype.card (B y).cells = n) :
    Fintype.card (glue hl hr anti A B).cells =
      Fintype.card (Complement l z r) * (m * n) := by
  rw [← Fintype.card_congr (factors hl hr anti A B),Fintype.card_sigma]
  simp only [Fintype.card_prod,ha,hb,sum_const,card_univ,smul_eq_mul]

end Complement

namespace Partition

variable {X : Type} [Fintype X] {a : X}

open scoped Flags.Complement

theorem tail_size (a : X) : Fintype.card (Tail a) = Fintype.card X - 1 :=
  (Fintype.card_subtype_compl (fun x => x = a)).trans
    (congrArg _ (Fintype.card_subtype_eq a))

theorem mate_size [Nontrivial X] (a : X) :
    Fintype.card (Partners a) = Fintype.card X - 1 :=
  (Fintype.card_congr (partners a)).symm.trans (tail_size a)

def Target (a : X) (r : Rule (⊥ : Setoid X) ⊤) :=
  r.Single ((Fintype.card X : ℤ) - 1) ∧
  Fintype.card r.cells = (Fintype.card X - 1).factorial ∧
  ∀ x, r.point x = none → Comb a x

theorem trivial [Subsingleton X] (a : X) :
    ∃ r, Target a r := by
  have eq : (⊥ : Setoid X) = ⊤ :=
    Setoid.eq_top_iff.mpr fun i j => Subsingleton.elim i j
  have h : Short (⊥ : Setoid X) ⊤ := by
    rw [eq]
    exact Short.singleton _
  have count : Fintype.card X = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨a,fun i => Subsingleton.elim i a⟩
  refine ⟨h.rule,?_,?_,fun _ _ _ _ i j _ => Or.inr (Subsingleton.elim i j)⟩
  · intro x _
    simp [rank,h.all x,eq,count]
  · rw [h.count bot_le,count]
    rfl

theorem above {b : X} (h : b ≠ a)
    {r : Rule (⊥ : Setoid (Tail b)) ⊤} (hr : Target (contract h a) r) :
    ∃ v : Rule (Setoid.ker (contract h)) ⊤,
      v.Single ((Fintype.card X : ℤ) - 1 - 1) ∧
      Fintype.card v.cells = (Fintype.card X - 2).factorial ∧
      ∀ x, v.point x = none → ∀ i ∈ x.val, Spine a i := by
  let f := pull (contract h) (onto h)
  have fl : f ⊥ = Setoid.ker (contract h) := rfl
  have fr : f ⊤ = ⊤ := rfl
  have full : ∀ i, Setoid.ker (contract h) ≤ i → i ≤ ⊤ → ∃ s, f s = i :=
    fun i hi _ => image _ _ i hi
  refine ⟨Send.rule f fl fr full r,?_,?_,?_⟩
  · have hp := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨a⟩)
    have he := tail_size b
    exact Send.single f fl fr full r (by
      convert hr.1 using 1
      omega)
  · rw [← Fintype.card_congr (Send.biject f fl fr full r),hr.2.1,tail_size,Nat.sub_sub]
  · intro x hx i hi
    have hg := (Send.noPoint f fl fr full r x).mp hx
    let y := (Send.iso f fl fr full).symm x
    have him : i ∈ (Send.send f fl fr y).val := by
      change i ∈ ((Send.iso f fl fr full) y).val
      rwa [show Send.iso f fl fr full y = x from Equiv.apply_symm_apply _ x]
    obtain ⟨j,hj,rfl⟩ := mem_map.mp him
    exact rooted h (hr.2.2 y hg j hj)

end Partition
end Flags

end LieVertices

end
end CommutingLifts
