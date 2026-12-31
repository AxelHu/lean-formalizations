module
public import CommutingLifts.LieVerticesResidualSlice
public import CommutingLifts.LieVerticesLieTracked

/-!
# Recover split endomorphism residues at a vertex using the local regular slice.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin
namespace Residual

variable {K G M U : Type} [Field K] [Group G] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]

local notation "A" => MonoidAlgebra K G
open Regular

variable [Fintype G] {P : Subgroup G} [Fintype (Weyl P)] {K' Y : Type}
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K (Weyl P)) Y]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    [StablePowers (End K M)] [StablePowers (End K Y)] {p t : ℕ} [Fact p.Prime] [CharP K p]

theorem from_model (s : Retract A M U) (hi : Indecomposable A U) (hv : Vertex K P U)
    (c : Model K P M Y)
    (hc : ∀ r : K, c.realize (localize P (homothety K G M r)) = homothety K (Weyl P) Y r)
    {D : Slice K (Weyl P) (Sn t) Y ↥(lie K t)} (a : Good p D) :
    Scalar K G U := by
  have h := c.label_at_vertex s hi hv
  let r := Retract.ofIdem ((s.projector_idem.map (localize P)).map c.onEnd)
  refine corner s (c.realize.toRingHom.comp (localize P)) ?_ hc
  exact from_slice a r h.1 h.2

end Residual

end LieVertices

end
end CommutingLifts
