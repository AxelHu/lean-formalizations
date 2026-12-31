module
public import CommutingLifts.LieVerticesOrbitRankEuler
public import CommutingLifts.LieVerticesDadeLocal

/-!
# A fixed-cell formula for endomorphisms in defining characteristic.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction MulAction Dade Norms Actual
namespace OrbitRank

variable {G X : Type} [Group G] [MulAction G X] [Fintype X]
    [DecidableEq X] {p : ℕ} [Fact p.Prime] {s : Subgroup G → ℤ}
    {a : Space G (ZMod p)} {c : Box.System G (ZMod p) X}

def alt (w : X → ℤ) (P : Subgroup G) : ℚ :=
  ∑ i : fixedPoints P X, (-1 : ℚ) ^ w i.val

theorem sign_square (n : ℤ) : ((-1 : ℚ)^n)^2 = 1 := by
  rw [sq, ← mul_zpow, neg_mul_neg, one_mul, one_zpow]

variable [Fintype G] (gp : IsPGroup p G)
include gp

theorem modular (ha : a.Models c) (hc : ∀ V, c.At V (s V)) :
    (∑ g : G, (alt c.w (Subgroup.zpowers g)) ^ 2) =
      (Nat.card G : ℚ) * (finrank (ZMod p) (fixed (a.ρ.linHom a.ρ)) : ℚ) := by
  obtain ⟨u,_⟩ := id ha
  let : FiniteDimensional (ZMod p) a.V := .of_injective u.toLinearMap u.injective
  let d := fun P : Subgroup G =>
    finrank (ZMod p) (Homology (lin (restriction P c.d)))
  have he := (ha.at_subgroup (gp.to_subgroup ⊤) hc).2
  have h (P : Subgroup G) : Nat.card (Brauer P (End (ZMod p) a.ρ.asModule)) =
      p ^ (d P * d P) := by
    obtain ⟨m⟩ := (ha.at_subgroup (gp.to_subgroup P) hc).1
    rw [size m.iso, (inner (gp.to_subgroup P) c.hd c.square).asModuleEquiv.finrank_eq]
  have hq (P : Subgroup G) : (alt c.w P)^2 = ((d P * d P : ℕ) : ℚ) := by
    have e : alt c.w P = (-1 : ℚ) ^ (s P) * d P :=
      count c.step_at (restricted_square (gp.to_subgroup P) c.hd c.square) (hc P)
    rw [e, mul_pow, sign_square, one_mul, sq, Nat.cast_mul]
  simp_rw [hq]
  rw [← Nat.cast_sum, prime gp a.ρ he (fun g => h (Subgroup.zpowers g)),
    Nat.cast_mul, mul_comm]

end OrbitRank

end LieVertices

end
end CommutingLifts
