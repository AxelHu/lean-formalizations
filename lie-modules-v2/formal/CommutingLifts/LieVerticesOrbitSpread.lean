module
public import CommutingLifts.LieVerticesOrbitEntry
public import CommutingLifts.LieVerticesSliceParts

/-!
# Extending lower operators over all section and building coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Regular

variable {A G K Y Z T : Type} [Group G] [Fintype G] [Field K]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y]
    [AddCommGroup Z] [Module K Z] [AddCommGroup T] [Module K T]

omit [Fintype G] in
theorem invariant (f : End K Y) (h : ∀ g : G, (act K G Y g).comp f = f.comp (act K G Y g)) :
    f ∈ invariantRing G (End K Y) := by
  intro g
  change act K G Y g * f * act K G Y g⁻¹ = f
  have hc : act K G Y g * f = f * act K G Y g := h g
  rw [hc,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

omit [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y] in
theorem change_first (ρ : Representation K G Y) (i : Z →ₗ[K] Y)
    (e : T ≃ₗ[K] Z) (h : Function.Bijective (expansion ρ i)) :
    Function.Bijective (expansion ρ (i.comp e.toLinearMap)) := by
  let b : (G → T) ≃ₗ[K] (G → Z) := LinearEquiv.piCongrRight fun _ => e
  have eq : ⇑(expansion ρ (i.comp e.toLinearMap)) = expansion ρ i ∘ b := by
    funext f
    rw [Function.comp_apply,expansion_apply,expansion_apply]
    rfl
  rw [eq]
  exact h.comp b.bijective

end Regular

open Module Actual Dynkin MulAction Equiv
namespace Flags.Partition.Normal
open scoped Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

open _root_.CommutingLifts.LieVertices.Regular
local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)
variable {t : ℕ} (e : Index P (Letter n) ≃ Letter t)
variable (S : Sylow p (MulAut P)) (B : Grid P (Letter n))

variable [Nonempty (Letter t)] (ht : 1 ≤ t)

theorem spread_entry (hn : 1 ≤ n) (a : X) (w : W)
    (f : invariantRing (Sn t) (End K ↥(lie K t))) :
    ∃ b : invariantRing (Weyl P) (End K Y), ∀ z,
      b.val (entry grp s K e B ht a w z) = entry grp s K e B ht a w (f.val z) := by
  let l := smallLie K e ht
  let r := coordinates grp s K a
  let k := l.symm.toLinearMap.comp (f.val.comp l.toLinearMap)
  let b := operate r k
  let : Finite (Sections P X) := Nat.finite_of_card_ne_zero
    (by rw [section_card s hn];exact pow_ne_zero _ (ne_of_gt Nat.card_pos))
  have h : b ∈ invariantRing (Weyl P) (End K Y) := by
    apply _root_.CommutingLifts.LieVertices.Regular.invariant
    intro g
    apply on_pins r
    intro j v z
    dsimp only [LinearMap.comp_apply,b,r]
    rw [operate_pin,pin_action,pin_action,operate_pin]
    exact congrArg (pin (coordinates grp s K a) _ _) (lift_commutes K e ht f _ z).symm
  refine ⟨⟨b,h⟩,fun z => ?_⟩
  change operate r k (pin r (Grid.slice B) w (l.symm z)) =
    pin r (Grid.slice B) w (l.symm (f.val z))
  rw [operate_pin]
  exact congrArg (fun u : lie K t => pin r (Grid.slice B) w (l.symm (f.val u)))
    (l.apply_symm_apply z)

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
