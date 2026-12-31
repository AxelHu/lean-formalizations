module
public import CommutingLifts.LieVerticesSplit

/-!
# Mixed Hom comparison with a splitting equivariant only on the vertex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Differential.Split.Equivariant

variable {G R A : Type} [Group G] [Fintype G] [Ring R] [Ring A]
    [MulSemiringAction G R] [MulSemiringAction G A]
    {P : Subgroup G} {d : R} {c : Split d A} (s : c.Equivariant P)

omit [Fintype G] in
include s in
theorem fixedBy : d ∈ invariantRing P R := fun g => s.fixed g.val

def delta : Brauer P R := br P ⟨d, s.fixedBy⟩

theorem stable (g : NormGroup P) : normalAct g s.delta = s.delta :=
  congrArg (br P) (show conjugate g ⟨d, s.fixedBy⟩ = ⟨d, s.fixedBy⟩ from
    Subtype.ext (s.fixed g.val))

/-- A cycle modulo proper traces can be represented by a genuine fixed cycle. -/
theorem representative (x : Brauer P R) (hx : s.delta*x = x*s.delta) :
    ∃ y : invariantRing P R, d*y.val = y.val*d ∧ br P y = x := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
  let D : invariantRing P R := ⟨d, s.fixedBy⟩
  have hz : br P (D*v - v*D) = 0 := by
    rw [map_sub, map_mul, map_mul]
    exact sub_eq_zero.mpr hx
  refine ⟨v - fixedMap c.down s.down (D*v - v*D), c.corrected v.val, ?_⟩
  rw [map_sub, ← brauerMap_br, hz, map_zero, sub_zero]

/-- Localize the additive contraction. The multiplicative assertion uses closed
representatives, since the splitting maps themselves need not preserve products. -/
def descend : Split s.delta (Brauer P A) where
  sq := by
    change br P _ * br P _ = _
    rw [← map_mul, ← map_zero (br P)]
    exact congrArg (br P) (Subtype.ext c.sq)
  proj := brauerMap c.proj s.proj
  sectionMap := brauerMap c.sectionMap s.sectionMap
  up := brauerMap c.up s.up
  down := brauerMap c.down s.down
  retract := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (br P) (Subtype.ext (c.retract x.val))
  closed := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    change br P _ * br P _ = br P _ * br P _
    rw [← map_mul, ← map_mul]
    exact congrArg (br P) (Subtype.ext (c.closed x.val))
  exacts := by
    intro h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective h
    change brauerMap _ _ (br P _ * br P x + br P x * br P _) = 0
    rw [← map_mul, ← map_mul, ← map_add, brauerMap_br, ← map_zero (br P)]
    exact congrArg (br P) (Subtype.ext (c.exacts x.val))
  homotopy := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    let D : invariantRing P R := ⟨d, s.fixedBy⟩
    change brauerMap _ _ (brauerMap _ _ (br P x)) +
      (br P D * brauerMap _ _ (br P x) + brauerMap _ _ (br P x) * br P D) +
      brauerMap _ _ (br P D * br P x - br P x * br P D) = br P x
    simp only [brauerMap_br, ← map_mul, ← map_sub, ← map_add]
    exact congrArg (br P) (Subtype.ext (c.homotopy x.val))
  unit := by
    rw [← map_one (br P)]
    exact congrArg (br P) (Subtype.ext c.unit)
  mult := by
    intro x y hx hy
    obtain ⟨v, hv, rfl⟩ := s.representative x hx
    obtain ⟨w, hw, rfl⟩ := s.representative y hy
    rw [← map_mul, brauerMap_br, brauerMap_br, brauerMap_br, ← map_mul]
    exact congrArg (br P) (Subtype.ext (c.mult _ _ hv hw))

theorem natural_on_cycles (g : NormGroup P) (x : cycles s.delta) :
    s.descend.proj (normalAct g x.val) = normalAct g (s.descend.proj x.val) := by
  obtain ⟨v, hv, he⟩ := s.representative x.val (cycle x)
  rw [← he]
  exact congrArg (br P) (Subtype.ext (s.natural g _ hv))

/-- The canonical algebra isomorphism retains the full normalizer action. -/
theorem normalizer (g : NormGroup P) (x : Homotopy s.delta) :
    s.descend.comparison (onHomotopy (normalAct g) (s.stable g) x) =
      normalAct g (s.descend.comparison x) := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact s.natural_on_cycles g v

end Differential.Split.Equivariant

end LieVertices

end
end CommutingLifts
