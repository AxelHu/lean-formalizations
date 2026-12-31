module
public import CommutingLifts.LieVerticesBundleLocal

/-!
# A local dimension bound forces a single summand over a p-group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Cap

variable {G K M Y : Type} [Group G] [Fintype G] [Field K]
  [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
  [IsScalarTower K (MonoidAlgebra K G) M] [AddCommGroup Y] [Module K Y]
  {P : Subgroup G} [Module (MonoidAlgebra K (Weyl P)) Y]
  [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y] [FiniteDimensional K M]
  [FiniteDimensional K Y] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem single_at (grp : IsPGroup p G) (c : Model K P M Y)
    (h : finrank K Y = Nat.card (Weyl P))
    (only : ∀ e : invariantRing G (End K M), Primitive e → AtVertex P e) :
    Indecomposable (MonoidAlgebra K G) M ∧ Vertex K P M := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let : Nontrivial Y := Module.nontrivial_of_finrank_pos (R := K)
    (by rw [h]; exact Nat.card_pos)
  obtain ⟨ι,fi,⟨d⟩⟩ := exists_parts (K := K) (G := G) (M := M)
  have hi : Nonempty ι := by
    by_contra! hh
    have eq := d.total
    rw [Fintype.sum_empty] at eq
    let hmap := c.iso.toRingHom.comp ((br P).comp (restrict P))
    exact zero_ne_one (α := End K Y) (by simpa using congrArg hmap eq)
  have equiv : d.Occurs P ≃ ι :=
    Equiv.subtypeUnivEquiv fun i => (d.vertex_iff P i).mpr (only _ (d.prim i))
  obtain ⟨κ,fκ,⟨s⟩⟩ := c.refinement d
  have gp : IsPGroup p (Weyl P) := (grp.to_subgroup (NormGroup P)).to_quotient _
  obtain ⟨a,ha⟩ := gp.exists_card_eq
  have count := Small.Bounds.projective_count (c.actualParts d s)
    (show p^a ∣ Nat.card (Weyl P) from dvd_of_eq ha.symm)
  rw [Fintype.card_congr (c.occurrences d s),Fintype.card_congr equiv,h,ha] at count
  have bound := Nat.le_of_mul_le_mul_left
    (show p^a * Fintype.card ι ≤ p^a * 1 by simpa only [mul_one] using count)
    (pow_pos (Fact.out : p.Prime).pos _)
  have ind := (Small.parts_one d).mp (Nat.le_antisymm bound (Fintype.card_pos_iff.mpr hi))
  let r : Retract (MonoidAlgebra K G) M M := ⟨1,1,fun _ => rfl⟩
  exact ⟨ind,(r.vertex ind P).mpr (only _ (r.projector_primitive.mpr ind))⟩

end Cap

end LieVertices

end
end CommutingLifts
