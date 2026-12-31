module
public import CommutingLifts.LieVerticesDadePoint
public import CommutingLifts.LieVerticesDadeExponent

/-!
# Realizing integer coefficients by tensor powers and duals
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open scoped TensorProduct


namespace Space

variable {a b : Space G K} {s t : Subgroup G → ℤ}

def power (a : Space G K) : ℕ → Space G K
  | 0 => basic G K
  | n+1 => (a.power n).tensor a

def signed (a b : Space G K) (z : ℤ) : Space G K :=
  if 0 ≤ z then a.power z.toNat else b.power (-z).toNat

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] (gp : IsPGroup p G)

include gp in
theorem Witness.power (h : a.Witness s) (n : ℕ) :
    (a.power n).Witness (fun V => (n : ℤ) * s V) := by
  induction n with
  | zero =>
    rw [Space.power]
    exact (start (K := K) gp).same (fun V => by simp)
  | succ n ih =>
    rw [Space.power]
    exact (Witness.product gp ih h).same (fun V => by simp [add_mul])

include gp in
theorem Witness.signed (ha : a.Witness s) (hb : b.Witness (fun V => -s V)) (z : ℤ) :
    (a.signed b z).Witness (fun V => z * s V) := by
  unfold Space.signed
  split
  next hz => exact (Witness.power gp ha z.toNat).same (fun V => by rw [Int.toNat_of_nonneg hz])
  next hz =>
    apply (Witness.power gp hb (-z).toNat).same
    intro V
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -z),neg_mul_neg]

end Space

open Space

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] (e : Source.Elementary G p)

def factor (K : Type) [Field K] (p : ℕ) (Q : Subgroup G) : Space G K :=
  (positive G K (G ⧸ Q)).signed (negative G K (G ⧸ Q)) (exponent p Q)

include e in
theorem factor_model {Q : Subgroup G} (hq : Q < ⊤) :
    (factor K p Q).Witness (fun V => exponent p Q * (if V ≤ Q then 1 else 0)) := by
  have hx : IsEmpty (fixedPoints (⊤ : Subgroup G) (G ⧸ Q)) :=
    not_nonempty_iff.mp (fun h => hq.not_ge ((fixed_iff ⊤ Q e.comm).mp h))
  refine Space.Witness.signed (s := fun V => if V ≤ Q then 1 else 0) e.pgroup ?_ ?_ _
  · exact ⟨_,inferInstance,inferInstance,inferInstance,direct G K (G ⧸ Q),
      direct_model G,fun V => (degrees V Q e.comm K).1,only_point hx⟩
  · exact ⟨_,inferInstance,inferInstance,inferInstance,reverse G K (G ⧸ Q),
      reverse_model G,fun V => (degrees V Q e.comm K).2,only_point hx⟩

end Dade

end LieVertices

end
end CommutingLifts
