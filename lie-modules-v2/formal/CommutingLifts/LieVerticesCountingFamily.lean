module
public import CommutingLifts.LieVerticesInversion
public import CommutingLifts.LieVerticesSourceSize
public import CommutingLifts.LieVerticesActualFlags

/-!
# The actual family of supported subgroups and its triangular equations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] {V Q : Subgroup G} {p : ℕ}

/-- Match the group-element formulation of the incidence calculation. -/
theorem supported_iff : Supported Q X p ↔ Marks.FreeElementary p X Q := by
  constructor
  · rintro ⟨c, e, f⟩
    exact ⟨fun x hx y hy => congrArg Subtype.val (c ⟨x,hx⟩ ⟨y,hy⟩),
      fun x hx => congrArg Subtype.val (e ⟨x,hx⟩),
      fun x hx a ha => congrArg Subtype.val (f ⟨x,hx⟩ a ha)⟩
  · intro h
    exact ⟨fun x y => Subtype.ext (h.abelian _ x.property _ y.property),
      fun x => Subtype.ext (h.exponent _ x.property),
      fun x a ha => Subtype.ext (h.free _ x.property a ha)⟩

theorem supported_down (h : Supported Q X p) (hv : V ≤ Q) : Supported V X p :=
  supported_iff.mpr ((supported_iff.mp h).down hv)

theorem supported_bot (p : ℕ) (G X : Type) [Group G] [MulAction G X] :
    Supported (⊥ : Subgroup G) X p :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _⟩

theorem elementary (h : Supported Q X p) : Source.Elementary Q p := ⟨h.1,h.2.1⟩

theorem size_zero (p : ℕ) : size p 0 = 1 := by simp [size]

theorem size_succ (p a : ℕ) :
    size p (a+1) = (p^(a+1)-1) * size p a := by
  rw [size, prod_range_succ, mul_comm]
  rfl

variable [Fintype G]

/-- One term per actual subgroup, with no quotient by conjugation. -/
def family (p : ℕ) (G X : Type) [Group G] [Fintype G] [MulAction G X] :
    Finset (Subgroup G) := Marks.nodes p G X

@[simp] theorem mem_family : Q ∈ family p G X ↔ Supported Q X p :=
  Marks.mem_nodes.trans supported_iff.symm

def nextLevel (p : ℕ) (X : Type) [MulAction G X] (V : Subgroup G) :=
  Marks.overgroups p X V

@[simp] theorem mem_nextLevel :
    Q ∈ nextLevel p X V ↔ Supported Q X p ∧ V ≤ Q ∧ Nat.card Q = p * Nat.card V := by
  simp only [nextLevel, Marks.overgroups, mem_filter, Marks.mem_nodes, supported_iff,
    Marks.oneStep]

def Triangular (p : ℕ) (X : Type) [MulAction G X] (w : Subgroup G → ℕ) (y : ℕ → ℕ) :=
  ∀ V : Subgroup G, Supported V X p → y (height p V) =
    ∑ Q ∈ (family p G X).filter (V ≤ ·), w Q * size p (height p Q - height p V)

theorem weighted_eq (p : ℕ) (X : Type) [MulAction G X] (w : Subgroup G → ℕ)
    (V : Subgroup G) :
    Marks.weighted p X w V =
      ∑ Q ∈ (family p G X).filter (V ≤ ·), w Q * size p (height p Q - height p V) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro Q _
  rw [Marks.coefficient, Marks.size_prod]
  split
  · exact mul_comm _ _
  · exact zero_mul _

variable [Fact p.Prime]

theorem card_height (h : Supported Q X p) :
    Nat.card Q = p ^ height p Q :=
  (supported_iff.mp h).size

theorem height_lt (h : Supported Q X p) (hv : V < Q) :
    height p V < height p Q :=
  (supported_iff.mp h).rank_lt hv

theorem height_le (h : Supported Q X p) (hv : V ≤ Q) :
    height p V ≤ height p Q := by
  rcases hv.eq_or_lt with rfl | ht
  · exact le_rfl
  · exact (height_lt h ht).le

theorem height_next (h : Q ∈ nextLevel p X V) :
    height p Q = height p V + 1 :=
  (supported_iff.mp (mem_nextLevel.mp h).1).next_rank (mem_nextLevel.mp h).2

theorem one_step {w : Subgroup G → ℕ} {y : ℕ → ℕ}
    (h : Triangular p X w y) (hv : Supported V X p) :
    y (height p V) = w V + (p-1) * (nextLevel p X V).card * y (height p V + 1) :=
  Marks.uniform_step (supported_iff.mp hv) w y fun Q hQ =>
    (weighted_eq p X w Q).trans (h Q (supported_iff.mpr hQ)).symm

end
end CommutingLifts.LieVertices.Counting
