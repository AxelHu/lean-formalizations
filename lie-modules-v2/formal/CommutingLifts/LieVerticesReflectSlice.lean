module
public import CommutingLifts.LieVerticesRestrictSlice

/-!
# Reflecting idempotent support on a single fixed subspace
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Regular
namespace Slice

variable {G H K Z Y : Type} [Group G] [Group H] [Field K]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y]
    [AddCommGroup Z] [Module K Z] [Module (MonoidAlgebra K H) Z] [IsScalarTower K (MonoidAlgebra K H) Z]
    [Fintype G]

variable (D : Slice K G H Y Z)
local notation "L" => Slice.toLayer D
local notation "U" => Layer.U (Slice.toLayer D)

local notation "E" => invariantRing G (End K Y)
local notation "J" => invariantRing H (End K Z)

variable {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p (D.toLayer.U))

omit [Fintype G] in
theorem detect_idem {A : Type} [Group A] [Fintype A] (hA : IsPGroup p A)
    (ρ : Representation K A Y) (e : End K Y) (he : IsIdempotentElem e)
    (hc : ∀ g y, e (ρ g y) = ρ g (e y))
    (hz : ∀ y, (∀ g, ρ g y = y) → e y = 0) :
    e = 0 := by
  apply LinearMap.ext
  intro x
  change e x = 0
  by_contra hx
  have commute (g : A) (y : Y) : (1-e) (ρ g y) = ρ g ((1-e) y) := by
    rw [LinearMap.sub_apply,LinearMap.sub_apply,one_apply_eq_self,one_apply_eq_self,
      map_sub,hc]
  have h0 : (1-e) (e x) = 0 := by
    rw [LinearMap.sub_apply,one_apply_eq_self]
    exact sub_eq_zero.mpr (LinearMap.congr_fun he.eq x).symm
  obtain ⟨y,hy,hfy,hfixed⟩ := Packet.kernel_fixed hA ρ (1-e) commute (e x) hx h0
  rw [LinearMap.sub_apply,one_apply_eq_self,hz y hfixed,sub_zero] at hfy
  exact hy hfy

omit [Fintype G] in
theorem test_invariant {A : Type} [Group A] [Fintype A] (hA : IsPGroup p A)
    (φ : A →* G) (e : E) (he : IsIdempotentElem e)
    (h : ∀ y, (∀ a, act K G Y (φ a) y = y) → e.val y = 0) : e = 0 := by
  have hi : e.val * e.val = e.val := congrArg (fun u : E => u.val) he.eq
  have hc (g : A) (y : Y) :
      e.val (act K G Y (φ g) y) = act K G Y (φ g) (e.val y) :=
    map_smul (asLinear e) (MonoidAlgebra.of K G (φ g)) y
  have hx := detect_idem hA ((act K G Y).comp φ) e.val hi hc h
  exact Subtype.ext hx

theorem zero_on {e : E} (hz : D.reduce e = 0) (z : Z) :
    e.val (D.fixed z) = 0 := by
  have h : (D.reduce e).val = (0 : End K Z) := congrArg Subtype.val hz
  exact (D.read e z).symm.trans ((congrArg D.fixed (LinearMap.congr_fun h z)).trans (map_zero D.fixed))

include hp in
theorem reflects {e : E} (he : IsIdempotentElem e) (hz : D.reduce e = 0) : e = 0 := by
  let φ : (Layer.U (D.toLayer)) →* G := (Layer.U D.toLayer).subtype
  refine test_invariant (K := K) (Y := Y) (G := G) (A := ↥(Layer.U D.toLayer)) (p := p)
    hp φ e he ?_
  intro y hy
  exact (congrArg e.val (D.generate_fixed (y := y) hy).symm).trans (D.zero_on hz _)

def Spreads : Prop :=
  ∀ f : J, ∃ b : E, ∀ z, b.val (D.entry z) = D.entry (f.val z)

theorem entry_determine (f : J) (b : E) (h : ∀ z, b.val (D.entry z) = D.entry (f.val z)) :
    D.reduce b = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  apply D.inj_fixed
  rw [D.read,fixed_apply,fixed_apply,D.expand,D.expand,map_sum]
  apply sum_congr rfl
  intro u _
  change asLinear b (MonoidAlgebra.of K G u.val • D.entry z) = _
  rw [map_smul]
  exact congrArg (act K G Y u.val) (h z)

theorem surjective (hs : D.Spreads) : Function.Surjective D.reduce := by
  intro f
  obtain ⟨b,hb⟩ := hs f
  exact ⟨b,D.entry_determine f b hb⟩

end Slice
end Regular

end LieVertices

end
end CommutingLifts
