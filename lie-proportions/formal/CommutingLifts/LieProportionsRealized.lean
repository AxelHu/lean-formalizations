module
public import CommutingLifts.LieProportionsTreeOps

/-!
# Realizing the ordered PBW monomials on arbitrary finite alphabets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

variable {K A : Type} [Field K] {m n : ℕ}

/-- Multiplication of actual word subspaces defined by the block projections. -/
theorem multiply_spaces {a : Regular K m} {b : Regular K n} {x y : Words K A}
    (hx : x ∈ space A a) (hy : y ∈ space A b) : x*y ∈ space A (splice a b) := by
  let Z := space A (splice a b)
  suffices h : space A a ≤ Z.comap (LinearMap.mulRight K y) from h hx
  apply space_induction
  intro u
  suffices h : space A b ≤ Z.comap (LinearMap.mulLeft K (put u a)) from h hy
  apply space_induction
  intro v
  change put u a * put v b ∈ Z
  rw [← put_splice]
  exact word_in_space _ _

end Place

namespace Necklaces.Tree

open Place Submodule

variable {K A : Type} [Field K] {n : ℕ} {B : Fin n → Type}
    {a : Generating K n} {z : Tags B → Words K A}

def Spans (a : Generating K n) (z : Tags B → Words K A) : Prop :=
  ∀ i, span K (Set.range (fun j => z ⟨i,j⟩)) = space A (a i)

theorem realized (h : Spans a z) (t : Tree (Fin n)) (x : Assign B t) :
    expression z (spell t x) ∈ space A (raw a t) := by
  induction t with
  | leaf i =>
    rw [spell,expression,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    change z ⟨i,x⟩ ∈ space A (a i)
    rw [← h i]
    exact subset_span ⟨x,rfl⟩
  | node s t hs ht =>
    rw [spell,← expression_mul]
    exact multiply_spaces (hs x.1) (ht x.2)

theorem realized_cast (h : Spans a z) (t : Tree (Fin n)) {k : ℕ} (e : t.deg = k)
    (x : Assign B t) : expression z (spell t x) ∈ space A (castOp (raw a) t e) := by
  subst k
  exact realized h t x

theorem rank_column [Fintype A] [∀ i, Fintype (B i)] (h : Spans a z)
    (hp : LinearIndependent K (expression z)) (c : Neck n) :
    Fintype.card (Assign B (canonical c)) ≤ tensorRank A (plainColumn a c) := by
  let t := canonical c
  let U := space A (plainColumn a c)
  have : Module.Finite K U := finite_space _ _
  let v : Assign B t → U := fun x => ⟨_,realized_cast h t (deg_canon c) x⟩
  have hv : LinearIndependent K v :=
    LinearIndependent.of_comp U.subtype (hp.comp _ (spell_injective t))
  rw [← space_rank]
  exact hv.fintype_card_le_finrank

end Necklaces.Tree

end LieProportions

end
end CommutingLifts
