module
public import CommutingLifts.LieVerticesTwoTrace
public import CommutingLifts.LieVerticesActual
public import CommutingLifts.LieVerticesHomotopy

/-!
# Endomorphisms for an involution as a one-periodic complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

namespace Involution

open Differential Module

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    {P : Subgroup G} {z : G}

def delta (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    (z : G) : End K V := 1 + act K G V z

theorem equivariant_iff (g : G) (f : End K V) :
    g • f = f ↔ act K G V g * f = f * act K G V g := by
  change act K G V g * f * act K G V g⁻¹ = f ↔ _
  constructor
  · intro e
    calc
      _ = (act K G V g * f * act K G V g⁻¹) * act K G V g := by
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = _ := by rw [e]
  · intro e
    rw [e, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem eq_cycles (h : TwoTrace.Pair P z) :
    invariantRing P (End K V) = cycles (delta K V z) := by
  ext f
  change (∀ g : P, g • f = f) ↔ (1 + act K G V z) * f = f * (1 + act K G V z)
  rw [add_mul, mul_add, one_mul, mul_one, add_right_inj, ← equivariant_iff]
  constructor
  · intro e
    exact e ⟨z,(h.mem z).mpr (Or.inr rfl)⟩
  · intro e g
    rw [Subgroup.smul_def]
    rcases (h.mem g.val).mp g.property with q|q
    · rw [q, one_smul]
    · rw [q, e]

variable [CharP K 2]

theorem twice {K U : Type} [Field K] [CharP K 2] [AddCommGroup U] [Module K U] (x : U) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun a : K => a • x) (CharTwo.add_self_eq_zero (1 : K))

theorem square (h : TwoTrace.Pair P z) : delta K V z * delta K V z = 0 := by
  unfold delta
  rw [add_mul, one_mul, mul_add, mul_one, ← map_mul, h.sq, map_one, add_comm (act K G V z)]
  exact twice (K := K) (1 + act K G V z)

theorem dh (h : TwoTrace.Pair P z) (a : End K V) :
    delta K V z * (a * act K G V z) + a * act K G V z * delta K V z = a + z • a := by
  have inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right h.sq
  change _ = a + act K G V z * a * act K G V z⁻¹
  unfold delta
  rw [inv, add_mul, one_mul, mul_add, mul_one, mul_assoc a, ← map_mul, h.sq,
    map_one, mul_one, add_add_add_comm, twice (K := K), zero_add, add_comm, mul_assoc]

theorem small_iff_null [Fintype G] (h : TwoTrace.Pair P z) (a : invariantRing P (End K V)) :
    a ∈ properTraces P (End K V) ↔
      RingEquiv.subringCongr (eq_cycles h) a ∈ nulls (delta K V z) := by
  change Small P a.val ↔ ∃ b : End K V, delta K V z * b + b * delta K V z = a.val
  rw [h.small]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b * act K G V z, (dh h b).trans hb⟩
  · rintro ⟨b, hb⟩
    refine ⟨b * act K G V z, ?_⟩
    rw [← dh h, mul_assoc b, ← map_mul, h.sq, map_one, mul_one]
    exact hb

end Involution

end Actual

end LieVertices

end
end CommutingLifts
