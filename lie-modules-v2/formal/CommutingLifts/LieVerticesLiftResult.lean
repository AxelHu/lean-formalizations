module
public import CommutingLifts.LieVerticesLiftCell

/-!
# Equivariant lifting from the local concentration hypotheses alone
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix MulAction Cancellation OrbitRank FlagAction
namespace HomotopyLift

variable {R X G : Type} [CommRing R] [Group G] [Fintype X] [DecidableEq X] [MulAction G X]

open Smith Descent
namespace Cell

attribute [local instance] LocalSplit.residueAlgebra

@[instance_reducible] def rational (p : ℕ) [Fact p.Prime] : Algebra (Zp p) ℚ :=
  (IsLocalization.lift (M := (primeIdeal p).primeCompl) (S := Zp p)
    (g := Int.castRingHom ℚ) (fun y => by
      apply isUnit_iff_ne_zero.mpr
      change (y.val : ℚ) ≠ 0
      have h : y.val ≠ 0 := by
        intro e
        exact Ideal.mem_primeCompl_iff.mp y.property (e.symm ▸ Ideal.zero_mem _)
      exact_mod_cast h)).toAlgebra

attribute [local instance] rational

variable {p : ℕ} [Fact p.Prime] (a : Cell G (Zp p) X)

abbrev residue := a.system (ZMod p)

abbrev special := action (over_stable a.stable (ZMod p))

theorem fiber (S : Type) [Field S] [Algebra (Zp p) S] {n : ℤ}
    (h : a.residue.At ⊥ n) :
    Fiber a.rep (action (over_stable a.stable S)) (onH S a.d) := by
  have sur := ZMod.ringHom_surjective (algebraMap (Zp p) (ZMod p))
  let _ := sur.isLocalHom _
  exact ⟨a.arbitrary sur (a.residue.at_bot h) S,move_base a.stable S⟩

variable {Y : Type} [Fintype Y] [DecidableEq Y] [MulAction G Y]
    [Fintype G] (gp : IsPGroup p G) (b : Cell G (Zp p) Y)
    {s : Subgroup G → ℤ}

include gp in
/-- Only concentration on the fixed subcomplexes of the reductions is assumed.
    The trivial subgroup is included, even if one or both homologies vanish. -/
theorem lift (h : ∀ P, a.residue.At P (s P) ∧ b.residue.At P (s P))
    (u : H (over (ZMod p) a.d) →ₗ[ZMod p] H (over (ZMod p) b.d))
    (hu : u ∈ MapLift.hom a.special b.special) :
    ∃ z : H a.d →ₗ[Zp p] H b.d, z ∈ MapLift.hom a.rep b.rep ∧
      ∀ x, u (onH (ZMod p) a.d x) = onH (ZMod p) b.d (z x) := by
  have sur := ZMod.ringHom_surjective (algebraMap (Zp p) (ZMod p))
  let _ := sur.isLocalHom _
  have ha := a.residue.at_bot (h ⊥).1
  have hb := b.residue.at_bot (h ⊥).2
  obtain ⟨fa,ma⟩ := a.regular sur ha
  obtain ⟨fb,mb⟩ := b.regular sur hb
  exact Descent.cells (a.fiber (ZMod p) (h ⊥).1) (b.fiber (ZMod p) (h ⊥).2)
    (a.fiber ℚ (h ⊥).1) (b.fiber ℚ (h ⊥).2) gp
    (a.identification (ZMod p)) (b.identification (ZMod p)) h
    (a.identification ℚ) (b.identification ℚ) rfl rfl
    (a.concentrated sur ha ℚ) (b.concentrated sur hb ℚ) u hu

end Cell
end HomotopyLift

end LieVertices

end
end CommutingLifts
