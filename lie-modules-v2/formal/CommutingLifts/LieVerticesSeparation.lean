module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Separation by an invariant functional in defining characteristic
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Columns

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} [Fact p.Prime]

theorem finite_orbit_span {T : Type*} [AddCommGroup T] [Module (ZMod p) T]
    {I : Type*} [Fintype I] (v : I → T) : Finite (Submodule.span (ZMod p) (Set.range v)) := by
  let U := Submodule.span (ZMod p) (Set.range v)
  let u (i : I) : U := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let f (a : I → ZMod p) : U := ∑ i, a i • u i
  apply Finite.of_surjective f
  intro x
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp x.property
  refine ⟨a, Subtype.ext ?_⟩
  change U.subtype (∑ i, a i • u i) = x.val
  simpa only [map_sum, map_smul, Submodule.subtype_apply, u] using ha

theorem divides_card {T : Type*} [AddCommGroup T] [Module (ZMod p) T] (u : T) (h : u ≠ 0) :
    p ∣ Nat.card T := by
  let f := LinearMap.toSpanSingleton (ZMod p) T u
  have hi : Function.Injective f.toAddMonoidHom := smul_left_injective (ZMod p) h
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using AddSubgroup.card_dvd_of_injective _ hi

/-- A finite p-group over any field of characteristic p, without a
dimension or finiteness assumption on the vector space or field. -/
theorem separate [Fintype G] [CharP K p] (hp : IsPGroup p G) (ρ : Representation K G V)
    (U : Submodule K V) (hU : ∀ g x, x ∈ U → ρ g x ∈ U) (hne : U ≠ ⊤) :
    ∃ w : Module.Dual K V, w ≠ 0 ∧ (∀ x ∈ U, w x = 0) ∧ ∀ g x, w (ρ g x) = w x := by
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hne) inferInstance
  let F := Module.Dual K V
  let incl := ZMod.castHom (dvd_refl p) K
  let _ : Module (ZMod p) F := Module.compHom F incl
  let orbit (g : G) : F := f.comp (ρ g)
  let W := Submodule.span (ZMod p) (Set.range orbit)
  have hfin : Finite W := finite_orbit_span (p := p) orbit
  have he : orbit 1 = f := by ext x; simp [orbit]
  let u : W := ⟨orbit 1, Submodule.subset_span (Set.mem_range_self _)⟩
  have hu : u ≠ 0 := fun h => hf (he.symm.trans (congrArg Subtype.val h))
  have hd := divides_card (p := p) u hu
  have stable (g : G) (w : F) (hw : w ∈ W) : w.comp (ρ g) ∈ W := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      exact Submodule.subset_span ⟨a*g, by ext x; simp [orbit]⟩
    | zero => exact W.zero_mem
    | add a b _ _ ha hb => exact W.add_mem ha hb
    | smul a b _ hb => exact W.smul_mem a hb
  let _ : MulAction G W := {
    smul g w := ⟨w.val.comp (ρ g⁻¹), stable g⁻¹ _ w.property⟩
    one_smul w := by
      apply Subtype.ext
      change w.val.comp (ρ (1 : G)⁻¹) = _
      ext x
      simp
    mul_smul g h w := by
      apply Subtype.ext
      change w.val.comp (ρ (g*h)⁻¹) = (w.val.comp (ρ h⁻¹)).comp (ρ g⁻¹)
      ext x
      simp
  }
  have hz : (0 : W) ∈ MulAction.fixedPoints G W := by
    intro g
    exact Subtype.ext rfl
  obtain ⟨w, hw, hw0⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hd hz
  refine ⟨w.val, fun he => hw0 (Subtype.ext he.symm), ?_, ?_⟩
  · intro x hx
    have vanishes (b : F) (hb : b ∈ W) : b x = 0 := by
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨g, rfl⟩ := hb
        have hy : f (ρ g x) ∈ Submodule.map f U := ⟨_, hU _ _ hx, rfl⟩
        rw [hker] at hy
        exact hy
      | zero => rfl
      | add a b _ _ ha hb =>
        change a x + b x = 0
        rw [ha, hb, add_zero]
      | smul a b _ hb =>
        change incl a * b x = 0
        rw [hb, mul_zero]
    exact vanishes w.val w.property
  · intro g x
    have h : w.val.comp (ρ g⁻¹⁻¹) = w.val := congrArg Subtype.val (hw g⁻¹)
    rw [inv_inv] at h
    exact DFunLike.congr_fun h x

end Columns

end LieVertices

end
end CommutingLifts
