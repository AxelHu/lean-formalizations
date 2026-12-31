module
public import CommutingLifts.LieVerticesCountingRanks
public import CommutingLifts.LieVerticesCountingDigits

/-!
# Three-column Sylow tables from the action recurrence
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin

/-- A is the free-action count, t the order of the subgroup, n the degree. -/
def row (p n t : ℕ) (A : ℕ → ℕ) (b : ℕ) : ℕ × ℕ × ℕ :=
  (A b / (size p b * p^(b.choose 2)),
    (A b * orbitFactor p n b - A (b+1) * orbitFactor p n (b+1)) / unitDim p t b,
    unitDim p t b)

def primeRow (p i b : ℕ) :=
  row p (p^i) (orderAt p i) (primeCount p i) b

def digitRow (p n b : ℕ) :=
  row p n (p^n.factorial.factorization p) (digitCount p n) b

variable {p n i : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι]

theorem row_formula {G X : Type} [Group G] [Fintype G] [MulAction G X] [Nonempty X]
    {Q : ι → Subgroup G} (h : Copies p X Q (localSize p n))
    (hs : ∀ i, Supported (Q i) X p) (b : ℕ) :
    ((stratum p G X b).card, copiesAt p Q b, unitDim p (Nat.card G) b) =
      row p n (Nat.card G) (fun j => actionCount p j G X) b := by
  rw [stratum_card, rank_multiplicity hs, action_tail h hs, action_tail h hs, row]

theorem prime_row {P : Sylow p (Sn (p^i))} {Q : ι → Subgroup P}
    (h : Copies p (Letter (p^i)) Q (localSize p (p^i)))
    (hs : ∀ j, Supported (Q j) (Letter (p^i)) p) (b : ℕ) :
    ((stratum p P (Letter (p^i)) b).card, copiesAt p Q b, unitDim p (Nat.card P) b) =
      primeRow p i b := by
  let := letter_nonempty (Nat.one_le_pow i p hp.out.pos)
  have he : (fun j => actionCount p j P (Letter (p^i))) = primeCount p i :=
    funext (fun j => sylow_prime_count p i j P)
  rw [row_formula h hs, he, sylow_power_order, primeRow, orderAt]

theorem digit_row {P : Sylow p (Sn n)} {Q : ι → Subgroup P} (hn : 1 ≤ n)
    (h : Copies p (Letter n) Q (localSize p n)) (hs : ∀ j, Supported (Q j) (Letter n) p)
    (b : ℕ) :
    ((stratum p P (Letter n) b).card, copiesAt p Q b, unitDim p (Nat.card P) b) =
      digitRow p n b := by
  let := letter_nonempty hn
  have he : (fun j => actionCount p j P (Letter n)) = digitCount p n :=
    funext (fun j => digit_product p n j P)
  rw [row_formula h hs, he, sylow_size, digitRow]

theorem prime_tail {P : Sylow p (Sn (p^i))} {Q : ι → Subgroup P}
    (h : Copies p (Letter (p^i)) Q (localSize p (p^i)))
    (hs : ∀ j, Supported (Q j) (Letter (p^i)) p) (b : ℕ) :
    tailDimension p Q b = primeCount p i b * orbitFactor p (p^i) b := by
  let := letter_nonempty (Nat.one_le_pow i p hp.out.pos)
  rw [action_tail h hs,sylow_prime_count]

theorem digit_tail {P : Sylow p (Sn n)} {Q : ι → Subgroup P} (hn : 1 ≤ n)
    (h : Copies p (Letter n) Q (localSize p n)) (hs : ∀ j, Supported (Q j) (Letter n) p)
    (b : ℕ) :
    tailDimension p Q b = digitCount p n b * orbitFactor p n b := by
  let := letter_nonempty hn
  rw [action_tail h hs,digit_product]

end
end CommutingLifts.LieVertices.Counting
