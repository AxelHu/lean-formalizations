module

public import CommutingLifts.LieVerticesHigherSubtotals

/-!
# One-step elementary-divisor recurrence over a PID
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



def advance (b k : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  b * f n + (∑ i ∈ range n, f i) + carry k n

theorem next_count (u k : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    u * f n + subtotal k f n = advance (u+1) k f n := by
  rw [advance,subtotal,sum_range_succ,Nat.succ_mul]
  omega

variable {B I L : Type} [CommGroup B] [Fintype B] [Fintype I] [AddCommGroup L]
    [Module R L] {χ : Option I → G →* B} {κ : Rep R (G × B) L}
    {ρ : Rep R G A} {q : R} {k : ℕ} {f g : ℕ → ℕ}
    (h : Profile ρ (Fintype.card B : R) q k f g) (a : Line.Sequence χ ρ κ)
    (s : B) (hs : Generates s)
    (hp : IsSMulRegular A (Fintype.card B : R)) (hd : q ∣ (Fintype.card B : R))

def advanceIso (n : ℕ) : GroupH κ (n+1) ≃ₗ[R]
    Powers.Blocks (Fintype.card B : R) q
      (advance (Fintype.card I + 1) k f n) (advance (Fintype.card I + 1) 0 g n) :=
  (a.derived s hs hp (n+1)).trans
    ((LinearEquiv.prodCongr
      ((LinearEquiv.piCongrRight fun _ : I => h.positive n).trans
        (Powers.copies _ _ I _ _)) (h.slots hp hd n)).trans
      ((Powers.combine _ _ _ _ _ _).trans
        (Powers.adjust _ _ (next_count _ _ _ _) (next_count _ _ _ _))))

def advanceZero : GroupH κ 0 ≃ₗ[R] (Fin (Fintype.card I * k) → R) :=
  (a.group 0).trans ((Line.degreeZero χ ρ hp).trans
    ((LinearEquiv.piCongrRight fun _ : I => h.zero).trans (Powers.times R R I k)))

def step : Profile κ (Fintype.card B : R) q (Fintype.card I * k)
    (advance (Fintype.card I + 1) k f) (advance (Fintype.card I + 1) 0 g) :=
  ⟨h.advanceZero a hp,h.advanceIso a s hs hp hd⟩

end Profile

end
end CommutingLifts.LieVertices.Higher
