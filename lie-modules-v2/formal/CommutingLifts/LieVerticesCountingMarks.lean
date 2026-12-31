module
public import CommutingLifts.LieVerticesCountingCosets

/-!
# From the fixed-coset sum over copies to actual subgroup weights
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Actual MulAction

variable {G X : Type} [Group G] [Fintype G] [MulAction G X] {p : ℕ}

theorem sum_stabilizers {Q : Subgroup G} (hQ : Supported Q X p)
    (f : Subgroup G → ℕ) :
    (∑ q : G ⧸ Q, f (stabilizer G q)) =
      ∑ R ∈ family p G X, if Conjugate Q R then Nat.card (Weyl R) * f R else 0 := by
  have ht (q : G ⧸ Q) (_ : q ∈ univ) : stabilizer G q ∈ family p G X :=
    mem_family.mpr ((coset_conjugate q).supported hQ)
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro R _
  have he (q : G ⧸ Q) (hq : q ∈ univ.filter (fun q : G ⧸ Q => stabilizer G q = R)) :
      f (stabilizer G q) = f R := congrArg f (mem_filter.mp hq).2
  rw [sum_congr rfl he, sum_const, smul_eq_mul, stabilizer_fibre]
  split <;> simp

theorem fixed_coset_count {Q : Subgroup G} (hQ : Supported Q X p) (V : Subgroup G) :
    Nat.card (fixedPoints V (G ⧸ Q)) =
      ∑ R ∈ (family p G X).filter (V ≤ ·),
        if Conjugate Q R then Nat.card (Weyl R) else 0 := by
  have h := sum_stabilizers hQ (fun R => if V ≤ R then 1 else 0)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, sum_filter]
  simp_rw [fixed_iff]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at h
  rw [h]
  apply sum_congr rfl
  intro R _
  split_ifs <;> simp

variable {ι : Type} [Fintype ι] (Q : ι → Subgroup G)

/-- One index per copy, before collecting the copies of a given type. -/
def Copies (p : ℕ) (X : Type) [MulAction G X] (Q : ι → Subgroup G) (y : ℕ → ℕ) : Prop :=
  ∀ V : Subgroup G, Supported V X p →
    y (height p V) = ∑ i, Nat.card (fixedPoints V (G ⧸ Q i)) *
      size p (height p (Q i) - height p V)

def multiplicity (R : Subgroup G) := Fintype.card {i // Conjugate (Q i) R}

def weight (R : Subgroup G) := Nat.card (Weyl R) * multiplicity Q R

theorem sum_copies (hs : ∀ i, Supported (Q i) X p) (f : Subgroup G → ℕ) :
    (∑ i, ∑ q : G ⧸ Q i, f (stabilizer G q)) =
      ∑ R ∈ family p G X, weight Q R * f R := by
  simp_rw [fun i => sum_stabilizers (hs i) f]
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  rw [← sum_filter, sum_const, smul_eq_mul, weight, multiplicity, Fintype.card_subtype]
  ac_rfl

variable {Q} {y : ℕ → ℕ}

theorem Copies.triangular (h : Copies p X Q y) (hs : ∀ i, Supported (Q i) X p) :
    Triangular p X (weight Q) y := by
  intro V hV
  rw [h V hV, sum_filter]
  have hs' := sum_copies Q hs (fun R =>
    if V ≤ R then size p (height p R - height p V) else 0)
  refine Eq.trans ?_ (Eq.trans hs' ?_)
  · apply sum_congr rfl
    intro i _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [fixed_iff, fun q : G ⧸ Q i => (coset_conjugate q).level p]
    rw [← sum_filter, sum_const, smul_eq_mul]
  · apply sum_congr rfl
    intro R _
    split <;> simp

theorem Copies.one_step [Fact p.Prime] (h : Copies p X Q y)
    (hs : ∀ i, Supported (Q i) X p) {V : Subgroup G} (hv : Supported V X p) :
    y (height p V) = Nat.card (Weyl V) * multiplicity Q V +
      (p-1) * (nextLevel p X V).card * y (height p V + 1) :=
  Counting.one_step (h.triangular hs) hv

theorem Copies.quotient [Fact p.Prime] (h : Copies p X Q y)
    (hs : ∀ i, Supported (Q i) X p) {V : Subgroup G} (hv : Supported V X p) :
    multiplicity Q V =
      (y (height p V) - (p-1) * (nextLevel p X V).card * y (height p V + 1)) /
        Nat.card (Weyl V) := by
  rw [h.one_step hs hv, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ Nat.card_pos]

end
end CommutingLifts.LieVertices.Counting
