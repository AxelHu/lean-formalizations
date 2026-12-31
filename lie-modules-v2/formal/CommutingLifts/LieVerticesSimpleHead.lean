module
public import CommutingLifts.LieVerticesClassification
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Projective covers from primitive endomorphisms, without choosing a radical series
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open Module

variable {R M P D : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [AddCommGroup D] [Module R D]

theorem Retract.iso_from_indecomposable (s : Retract R M P)
    (hi : Indecomposable R M) (hp : Nontrivial P) : Function.Bijective s.i := by
  have he : s.proj = 1 := (primitive_one_iff.mpr hi).minimal _ ⟨one_mul _,mul_one _⟩ s.idem
    (s.ne_zero.mpr hp)
  exact ⟨Function.LeftInverse.injective s.left,
    fun x => ⟨s.r x, LinearMap.congr_fun he x⟩⟩

namespace Head

/-- An epimorphism from a projective is a cover if no proper submodule
    of the source still maps onto the target. -/
structure Cover (f : P →ₗ[R] D) : Prop where
  projective : Projective R P
  onto : Function.Surjective f
  minimal : ∀ U : Submodule R P, Function.Surjective (f.comp U.subtype) → U = ⊤

theorem fixes [StablePowers (End R P)] (hi : Indecomposable R P)
    {f : P →ₗ[R] D} (hf : f ≠ 0) (x : End R P) (he : f.comp x = f) :
    Function.Bijective x := by
  have hpow (n : ℕ) : f.comp (x ^ n) = f := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ]
      exact (congrArg (fun a : P →ₗ[R] D => a.comp x) ih).trans he
  rcases (primitive_one_iff.mpr hi).alternative (x := x) ⟨one_mul _,mul_one _⟩ with
    ⟨n,hn⟩ | ⟨v,hv⟩
  · exact (hf ((hpow (n+1)).symm.trans (by rw [hn,LinearMap.comp_zero]))).elim
  · let t : Retract R P P := ⟨x,v,fun a => LinearMap.congr_fun hv a⟩
    exact t.iso_from_indecomposable hi hi.1

variable [IsSimpleModule R D]

theorem of_projective [StablePowers (End R P)] (hi : Indecomposable R P)
    (hp : Projective R P) {f : P →ₗ[R] D} (hf : f ≠ 0) : Cover f := by
  refine ⟨hp,LinearMap.surjective_of_ne_zero hf,?_⟩
  intro U h
  obtain ⟨s,hs⟩ := projective_lifting_property _ f h
  have hb := fixes hi hf (U.subtype.comp s) hs
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  obtain ⟨a,rfl⟩ := hb.2 x
  exact (s a).property

variable {f : P →ₗ[R] D} (c : Cover f)

include c in
theorem nonzero : f ≠ 0 := by
  obtain ⟨a,ha⟩ := @exists_ne D (IsSimpleModule.nontrivial R D) 0
  obtain ⟨p,rfl⟩ := c.onto a
  exact fun e => ha (LinearMap.congr_fun e p)

include c in
theorem ker_le (g : P →ₗ[R] D) : f.ker ≤ g.ker := by
  by_contra h
  have hn : g.comp f.ker.subtype ≠ 0 := by
    intro e
    exact h (fun x hx => LinearMap.congr_fun e (⟨x,hx⟩ : f.ker))
  have hy : Function.Surjective (f.comp (LinearMap.ker g).subtype) := by
    intro y
    obtain ⟨p,rfl⟩ := c.onto y
    -- g maps ker f onto D, so each coset of ker f meets ker g.
    obtain ⟨v,hv⟩ := LinearMap.surjective_of_ne_zero hn (g p)
    have ev : g v.val = g p := hv
    exact ⟨⟨p-v.val,by rw [LinearMap.mem_ker,map_sub,ev,sub_self]⟩,
      show f (p-v.val) = f p by rw [map_sub,LinearMap.mem_ker.mp v.property,sub_zero]⟩
  have eg : g = 0 := LinearMap.ker_eq_top.mp (c.minimal _ hy)
  exact hn (by rw [eg,LinearMap.zero_comp])

include c in
theorem factor (g : P →ₗ[R] D) : ∃ h : End R D, ∀ x, g x = h (f x) := by
  refine ⟨f.liftOfSurjective c.onto ⟨g,ker_le c g⟩, ?_⟩
  intro x
  simp

include c in
theorem detects (hi : Indecomposable R M) (u : M →ₗ[R] P) (h : f.comp u ≠ 0) :
    Function.Bijective u := by
  have hu : Function.Surjective u := by
    apply LinearMap.range_eq_top.mp
    apply c.minimal
    intro y
    obtain ⟨m,rfl⟩ := LinearMap.surjective_of_ne_zero h y
    exact ⟨u.rangeRestrict m,rfl⟩
  have hp := c.projective
  obtain ⟨i,he⟩ := LinearMap.exists_rightInverse_of_surjective u
    (LinearMap.range_eq_top.mpr hu)
  let r : Retract R M P := ⟨i,u,fun x => LinearMap.congr_fun he x⟩
  have hn : Nontrivial P := by
    by_contra ht
    have := not_nontrivial_iff_subsingleton.mp ht
    exact nonzero c (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero]; rfl)
  have hs := (r.iso_from_indecomposable hi hn).2
  refine ⟨?_,hu⟩
  intro x y
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  change r.r (r.i a) = r.r (r.i b) → _
  rw [r.left,r.left]
  exact congrArg r.i

include c in
theorem restriction (hi : Indecomposable R M)
    (i : M →ₗ[R] R) (y : D) (hne : (LinearMap.toSpanSingleton R D y).comp i ≠ 0) :
    Nonempty (M ≃ₗ[R] P) := by
  obtain ⟨a,rfl⟩ := c.onto y
  let u := (LinearMap.toSpanSingleton R P a).comp i
  have he : f.comp u = (LinearMap.toSpanSingleton R D (f a)).comp i := by
    apply LinearMap.ext
    intro x
    exact map_smul f (i x) a
  exact ⟨LinearEquiv.ofBijective u (detects c hi u (he.symm ▸ hne))⟩

end Head

end Actual

end LieVertices

end
end CommutingLifts
