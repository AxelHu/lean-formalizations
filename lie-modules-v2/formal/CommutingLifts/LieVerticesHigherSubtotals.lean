module

public import CommutingLifts.LieVerticesHigherProfile

/-!
# Summing the reduced coefficient groups at alternate degrees
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Group G] [Finite G] [AddCommGroup A] [Module R A] [Free R A] [Module.Finite R A]

namespace Profile

open Tensor

variable {ρ : Rep R G A} {p q : R} {k : ℕ} {f g : ℕ → ℕ} (h : Profile ρ p q k f g)
    (hp : IsSMulRegular A p) (hd : q ∣ p)

def reducedZero :
    GroupH (reduced p ρ) 0 ≃ₗ[R] Powers.Blocks p q (k + f 0) (g 0) :=
  (uct p ρ hp 0).trans
    ((LinearEquiv.prodCongr h.zeroMod ((killedSubIso p (h.killed hd 0)).trans
      (h.positive 0))).trans ((Powers.combine p q k 0 (f 0) (g 0)).trans
        (Powers.adjust p q rfl (Nat.zero_add _))))

def reducedPositive (n : ℕ) :
    GroupH (reduced p ρ) (n+1) ≃ₗ[R] Powers.Blocks p q (f n + f (n+1)) (g n + g (n+1)) :=
  (uctKilled p ρ hp (n+1) (h.killed hd n) (h.killed hd (n+1))).trans
    ((LinearEquiv.prodCongr (h.positive n) (h.positive (n+1))).trans
      (Powers.combine p q _ _ _ _))

def carry (k n : ℕ) : ℕ := if n % 2 = 0 then k else 0

def subtotal (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  (∑ i ∈ range (n+1), f i) + carry k n

theorem subtotal_step (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    subtotal k f (n+2) = f (n+1) + f (n+2) + subtotal k f n := by
  unfold subtotal carry
  rw [sum_range_succ f (n+2),sum_range_succ f (n+1),Nat.add_mod_right]
  omega

def slots : ∀ n, Slot.Family (groups (reduced p ρ)) 2 (n+2) ≃ₗ[R]
    Powers.Blocks p q (subtotal k f n) (subtotal 0 g n)
  | 0 =>
    let t := Slot.separate (groups (reduced p ρ)) 0 (k := 2) (by decide)
    let := Slot.empty (show 0 < 2 by decide)
    t.trans (LinearEquiv.prodUnique.trans ((h.reducedZero hp hd).trans
      (Powers.adjust p q (by simp [subtotal,carry,add_comm]) (by simp [subtotal,carry]))))
  | 1 =>
    let t := Slot.separate (groups (reduced p ρ)) 1 (k := 2) (by decide)
    let := Slot.empty (show 1 < 2 by decide)
    t.trans (LinearEquiv.prodUnique.trans ((h.reducedPositive hp hd 0).trans
      (Powers.adjust p q (by simp [subtotal,carry,sum_range_succ])
        (by simp [subtotal,carry,sum_range_succ]))))
  | n+2 =>
    let t := Slot.separate (groups (reduced p ρ)) (n+2) (k := 2) (by decide)
    t.trans ((LinearEquiv.prodCongr (h.reducedPositive hp hd (n+1)) (slots n)).trans
      ((Powers.combine p q _ _ _ _).trans
        (Powers.adjust p q (subtotal_step k f n).symm (subtotal_step 0 g n).symm)))

end Profile

end
end CommutingLifts.LieVertices.Higher
