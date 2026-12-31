module
public import CommutingLifts.LieVerticesColumnChoice

/-!
# Detecting injectivity on invariant vectors of a p-group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix

namespace Packet

variable {G X I V K : Type} [Group G] [Field K]

open MulAction

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p]

variable [AddCommGroup V] [Module K V]

theorem kernel_fixed (hp : IsPGroup p G) (ρ : Representation K G V)
    (T : End K V) (hT : ∀ g x, T (ρ g x) = ρ g (T x))
    (x : V) (hx : x ≠ 0) (hz : T x = 0) :
    ∃ y, y ≠ 0 ∧ T y = 0 ∧ ∀ g, ρ g y = y := by
  let incl := ZMod.castHom (dvd_refl p) K
  let _ : Module (ZMod p) V := Module.compHom V incl
  let W := Submodule.span (ZMod p) (Set.range (fun g => ρ g x))
  let hfin : Finite W := Columns.finite_orbit_span (p := p) (fun g => ρ g x)
  let u : W := ⟨ρ 1 x, Submodule.subset_span (Set.mem_range_self _)⟩
  have hu : u ≠ 0 := fun h => hx (by simpa [u] using congrArg Subtype.val h)
  have hd := Columns.divides_card (p := p) u hu
  have stable (g : G) (v : V) (hv : v ∈ W) : ρ g v ∈ W := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a,rfl⟩ := hv
      exact Submodule.subset_span ⟨g*a, by dsimp; rw [map_mul]; rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add v w _ _ h k => rw [map_add]; exact W.add_mem h k
    | smul a v _ h =>
      change ρ g (incl a • v) ∈ W
      rw [map_smul]
      exact W.smul_mem a h
  let _ : MulAction G W := {
    smul g v := ⟨ρ g v.val, stable g _ v.property⟩
    one_smul v := Subtype.ext (by change ρ 1 v.val = _; rw [map_one]; rfl)
    mul_smul a b v := Subtype.ext (by change ρ (a*b) v.val = _; rw [map_mul]; rfl)
  }
  have h0 : (0 : W) ∈ fixedPoints G W := fun g => Subtype.ext (map_zero (ρ g))
  obtain ⟨y,hy,hy0⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hd h0
  refine ⟨y.val,fun e => hy0 (Subtype.ext e.symm),?_,fun g => congrArg Subtype.val (hy g)⟩
  have vanished (v : V) (hv : v ∈ W) : T v = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a,rfl⟩ := hv
      rw [hT,hz,map_zero]
    | zero => exact map_zero _
    | add v w _ _ h k => rw [map_add,h,k,add_zero]
    | smul a v _ h =>
      change T (incl a • v) = 0
      rw [map_smul,h,smul_zero]
  exact vanished _ y.property

theorem detects (hp : IsPGroup p G) (ρ : Representation K G V)
    (T : End K V) (hT : ∀ g x, T (ρ g x) = ρ g (T x))
    (test : ∀ x, T x = 0 → (∀ g, ρ g x = x) → x = 0) :
    Function.Injective T := by
  intro x y e
  by_contra h
  obtain ⟨v,hv,h₁,h₂⟩ := kernel_fixed hp ρ T hT (x-y) (sub_ne_zero.mpr h)
    (by rw [map_sub,e,sub_self])
  exact hv (test v h₁ h₂)
end Packet

end LieVertices

end
end CommutingLifts
