module

public import CommutingLifts.LieVerticesCycleCountOperator

/-!
# The exact partition of admissible orbits under removal of p-parts
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Dynkin Higher MulAction
open scoped Classical

variable {n : ℕ} {X : Type} [MulAction (Sn n) X]
local notation "Cyc" => cycle n n
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {τ : Representation R (Sn n) M} (b : Monomial τ X)
variable {K : Type} [Field K] [Algebra R K] {ξ : K} {p m : ℕ}

abbrev Lost (ξ : K) (p : ℕ) := {o : Orbit n X // Admissible b ξ o ∧ p ∣ mult o}

def loss [Fintype X] (ξ : K) (p : ℕ) : ℕ := Fintype.card (Lost b ξ p)

theorem strip_weight (hn : 1 ≤ n) (hp : p.Prime) (hm : m ≠ 0)
    (hc : ∀ g x, (b.c g x)^m = 1) {o : Orbit n X} (h : ¬p ∣ mult o) :
    weight (stripped b p m) o = weight b o :=
  strip_fixed hp hm (hc _ _) (weight_order b hn o) h

theorem stripped_iff (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hp : p.Prime) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) (o : Orbit n X) :
    Admissible (stripped b p m) ξ o ↔ Admissible b ξ o ∧ ¬p ∣ mult o := by
  constructor
  · intro ha
    have hd := admissible_divides (stripped b p m) hn hξ (stripped_power b p hm hc) ha
    have h : ¬p ∣ mult o := fun h => Nat.not_dvd_ordCompl hp hm (h.trans hd)
    rw [Admissible,strip_weight b hn hp hm hc h] at ha
    exact ⟨ha,h⟩
  rintro ⟨ha,h⟩
  rw [Admissible,strip_weight b hn hp hm hc h]
  exact ha

/-- All surviving and lost orbits retain their original orbit labels. -/
def partition (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hp : p.Prime) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) :
    Good b ξ ≃ Good (stripped b p m) ξ ⊕ Lost b ξ p :=
  let e := (Equiv.sumCompl (fun o : Good b ξ => p ∣ mult o.val)).symm
  let keep := Equiv.subtypeSubtypeEquivSubtypeInter (Admissible b ξ) (fun o => ¬p ∣ mult o)
  let drop := Equiv.subtypeSubtypeEquivSubtypeInter (Admissible b ξ) (fun o => p ∣ mult o)
  (e.trans (Equiv.sumComm _ _)).trans (Equiv.sumCongr
    (keep.trans (Equiv.subtypeEquivRight (fun o => (stripped_iff b hn hξ hp hm hc o).symm))) drop)

variable [Fintype X]

theorem count_split (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hp : p.Prime) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) :
    count b ξ = count (stripped b p m) ξ + loss b ξ p := by
  rw [count,Fintype.card_congr (partition b hn hξ hp hm hc),Fintype.card_sum]
  rfl

theorem loss_good (ξ : K) (p : ℕ) :
    loss b ξ p = Fintype.card {o : Good b ξ // p ∣ mult o.val} :=
  (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (Admissible b ξ) (fun o => p ∣ mult o))).symm

theorem loss_zero (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hc : ∀ g x, (b.c g x)^m = 1) (h : ¬p ∣ m) : loss b ξ p = 0 := by
  have : IsEmpty (Lost b ξ p) :=
    ⟨fun o => h (o.property.2.trans (admissible_divides b hn hξ hc o.property.1))⟩
  exact Fintype.card_eq_zero

end
end CommutingLifts.LieVertices.CycleCount
