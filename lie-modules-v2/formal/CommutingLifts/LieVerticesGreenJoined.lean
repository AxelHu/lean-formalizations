module
public import CommutingLifts.LieVerticesGreenJoint

/-!
# A label-sensitive criterion for identifying both decompositions at once.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Green

variable {K G M S : Type} [Field K] [Group G] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S]

local notation "B" => Ambient K G M P S

variable {Y : Type} [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]

local notation "Z" => Room K (Weyl P) Y

variable [Fintype G] (c : Model K P (Ambient K G M P S) (Room K (Weyl P) Y))
    {U : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] (u : Retract (MonoidAlgebra K G) M U)
    {H : Subgroup G} {D V I : Type} [Group D] [AddCommGroup V] [Module K V]
    [Fintype D] [DecidableEq D] (A : InducedCorner.Data K P H S D V)
    (h : H ≤ NormGroup P) {ρ : Representation K D V} {χ : D →* K}
    {a : Chart (Weyl P) I D} (b : Frame ρ) (z : a.Section χ ρ Y)

def OnRight (c : Model K P (Ambient K G M P S) (Room K (Weyl P) Y))
    (A : InducedCorner.Data K P H S D V) (a : Chart (Weyl P) I D)
    (χ : D →* K) (b : Frame ρ) : Prop :=
  ∀ x, view ((c.realize (localize P (full M A))).val x) =
    (0,fun w => ∑ d : D, b.coeff d * (χ d * (view x).2 (w * a.inc d)))

variable [FiniteDimensional K M] [FiniteDimensional K S]

theorem joined (hs : InducedCorner.ConjugacyStable K S (N := NormGroup P) le_rfl)
    (hi : Indecomposable (MonoidAlgebra K P) S) (hv : Vertex K (⊤ : Subgroup P) S)
    (iu : Indecomposable (MonoidAlgebra K G) U) (vu : Vertex K P U)
    (hh : ∀ d, χ d * χ d = 1) (hl : Aligned c)
    (hm : Same ((trim c hl).realize (localize P u.projector)) z.projector)
    (hr : OnRight c A a χ b) :
    Pair P ((first K M P S).comp u).projector (near M A h) (full M A) := by
  let : StablePowers (End K B) := StablePowers.finite_dimension K _
  let v := (first K M P S).comp u
  have he := v.projector_primitive.mpr iu
  have ht := (v.vertex iu P).mp vu
  apply induced_pair M A h hs hi hv _ he ht
  have h₁ := west_same hm
  rw [← trimmed] at h₁
  have h₂ := crossing b z hh (c.realize (localize P (full M A))) hr
  have m := chain_same (((he.idem.map _).map _)) (((full_idem M A).map _).map _) h₁ h₂
  have hb := m.map c.realize.symm.toRingHom
  change Same (c.realize.symm (c.realize _)) (c.realize.symm (c.realize _)) at hb
  rw [c.realize.symm_apply_apply,c.realize.symm_apply_apply] at hb
  exact hb

end Green

end LieVertices

end
end CommutingLifts
