module
public import CommutingLifts.LieVerticesTraceTest
public import Mathlib.LinearAlgebra.Projection

/-!
# Idempotents, indecomposable modules and actual isomorphisms of direct summands
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open Submodule

variable {R M U V : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- A decomposition with two nonzero summands. -/
def Decomposable (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ p q : Submodule R M, IsCompl p q ∧ p ≠ ⊥ ∧ q ≠ ⊥

def Indecomposable (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ¬ Decomposable R M

theorem split_iff :
    Decomposable R M ↔ ∃ a : Module.End R M, IsIdempotentElem a ∧ a ≠ 0 ∧ a ≠ 1 := by
  constructor
  · rintro ⟨p, q, h, hp, hq⟩
    refine ⟨p.projection q h, isIdempotentElem_projection h, ?_, ?_⟩
    · exact fun h0 => hp ((range_projection h).symm.trans (LinearMap.range_eq_bot.mpr h0))
    · intro h1
      obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff q).mp hq
      have hg := projection_apply_right h ⟨x,hx⟩
      rw [h1] at hg
      exact hn hg
  · rintro ⟨a, ha, h0, h1⟩
    have hf (x : a.range) : a.rangeRestrict x = x := by
      obtain ⟨x, y, rfl⟩ := x
      exact Subtype.ext (LinearMap.congr_fun ha.eq y)
    refine ⟨a.range, a.rangeRestrict.ker, LinearMap.isCompl_of_proj hf,
      mt LinearMap.range_eq_bot.mp h0, ?_⟩
    intro hk
    rw [LinearMap.ker_rangeRestrict] at hk
    apply h1
    exact LinearMap.ext fun x => (LinearMap.ker_eq_bot.mp hk) (LinearMap.congr_fun ha.eq x)

theorem primitive_one_iff :
    Primitive (1 : Module.End R M) ↔ Indecomposable R M := by
  rw [Indecomposable, split_iff]
  constructor
  · intro h
    constructor
    · by_contra hs
      have hz : Subsingleton M := not_nontrivial_iff_subsingleton.mp hs
      exact h.nonzero (LinearMap.ext fun _ => Subsingleton.elim _ _)
    · rintro ⟨a, ha, h0, h1⟩
      exact h1 (h.minimal a ⟨one_mul _, mul_one _⟩ ha h0)
  · rintro ⟨hne, h⟩
    refine ⟨one_ne_zero, one_mul _, ?_⟩
    intro a _ ha h0
    exact by_contra fun h1 => h ⟨a, ha, h0, h1⟩

theorem primitive_map {A B : Type} [Ring A] [Ring B] (f : A ≃+* B) {a : A}
    (ha : Primitive a) : Primitive (f a) := by
  refine ⟨mt (map_eq_zero_iff f f.injective).mp ha.nonzero, ha.idem.map f, ?_⟩
  intro x hx hi hn
  obtain ⟨b, rfl⟩ := f.surjective x
  refine congrArg f (ha.minimal b ⟨?_, ?_⟩ ?_ ?_)
  · exact f.injective ((map_mul f _ _).trans hx.1)
  · exact f.injective ((map_mul f _ _).trans hx.2)
  · exact f.injective ((map_mul f _ _).trans hi.eq)
  · exact fun h => hn ((congrArg f h).trans (map_zero f))

structure Retract (R M U : Type) [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] where
  i : U →ₗ[R] M
  r : M →ₗ[R] U
  left : ∀ x, r (i x) = x

namespace Retract

variable (s : Retract R M U)

def ofCompl {p q : Submodule R M} (h : IsCompl p q) : Retract R M p :=
  ⟨p.subtype, p.projectionOnto q h, projectionOnto_apply_left h⟩

def ofIdem {a : Module.End R M} (ha : IsIdempotentElem a) : Retract R M a.range :=
  ⟨a.range.subtype, a.rangeRestrict, by
    rintro ⟨x, y, rfl⟩
    exact Subtype.ext (LinearMap.congr_fun ha.eq y)⟩

def proj : Module.End R M := s.i.comp s.r

theorem idem : IsIdempotentElem s.proj := by
  apply LinearMap.ext
  intro x
  exact congrArg s.i (s.left (s.r x))

theorem ne_zero : s.proj ≠ 0 ↔ Nontrivial U := by
  constructor
  · intro h
    by_contra ht
    have := not_nontrivial_iff_subsingleton.mp ht
    apply h
    apply LinearMap.ext
    intro x
    change s.i (s.r x) = 0
    rw [Subsingleton.elim (s.r x) 0, map_zero]
  · intro h hz
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    have he : s.i (s.r (s.i x)) = 0 := LinearMap.congr_fun hz (s.i x)
    rw [s.left] at he
    exact hx ((s.left x).symm.trans ((congrArg s.r he).trans (map_zero s.r)))

def push (a : Module.End R U) : Module.End R M := s.i.comp (a.comp s.r)
def pull (a : Module.End R M) : Module.End R U := s.r.comp (a.comp s.i)

theorem pull_push (x : Module.End R U) : s.pull (s.push x) = x := by
  ext u
  simp only [pull, push, LinearMap.comp_apply, s.left]

theorem push_pull (x : Module.End R M) (h : Inside s.proj x) : s.push (s.pull x) = x :=
  show s.proj * x * s.proj = x by rw [h.1, h.2]

theorem push_injective : Function.Injective s.push := Function.LeftInverse.injective s.pull_push

theorem inside (x : Module.End R U) : Inside s.proj (s.push x) := by
  constructor <;> apply LinearMap.ext <;> intro m <;>
    simp only [mul_apply_eq_comp, proj, push, LinearMap.comp_apply, s.left]

theorem push_mul (x y : Module.End R U) : s.push (x * y) = s.push x * s.push y := by
  apply LinearMap.ext
  intro m
  simp only [mul_apply_eq_comp, push, LinearMap.comp_apply, s.left]

theorem push_zero : s.push 0 = 0 := by
  apply LinearMap.ext
  intro m
  exact map_zero s.i

theorem primitive : Primitive s.proj ↔ Indecomposable R U := by
  rw [← primitive_one_iff]
  constructor
  · intro h
    refine ⟨?_, one_mul _, ?_⟩
    · exact fun hz => h.nonzero ((congrArg s.push hz).trans s.push_zero)
    intro x _ hi hn
    apply s.push_injective
    exact h.minimal _ (s.inside x) ((s.push_mul x x).symm.trans (congrArg s.push hi.eq))
      (fun hz => hn (s.push_injective (hz.trans s.push_zero.symm)))
  · intro h
    refine ⟨s.ne_zero.mpr (primitive_one_iff.mp h).1, s.idem, ?_⟩
    intro x hx hi hn
    have he := s.push_pull x hx
    suffices s.pull x = 1 from he.symm.trans (congrArg s.push this)
    refine h.minimal _ ⟨one_mul _, mul_one _⟩ ?_ ?_
    · apply s.push_injective
      rw [s.push_mul, he, hi.eq]
    · exact fun hz => hn (he.symm.trans ((congrArg s.push hz).trans s.push_zero))

theorem same (t : Retract R M V) : Same s.proj t.proj ↔ Nonempty (U ≃ₗ[R] V) := by
  constructor
  · rintro ⟨x, y, hxy, hyx⟩
    have hx : x * t.proj * y = s.proj := by
      rw [← hyx, ← mul_assoc, mul_assoc (x * y), hxy, s.idem.eq]
    have hy : y * s.proj * x = t.proj := by
      rw [← hxy, ← mul_assoc, mul_assoc (y * x), hyx, t.idem.eq]
    refine ⟨LinearEquiv.ofLinearMap (t.r.comp (y.comp s.i)) (s.r.comp (x.comp t.i)) ?_ ?_⟩
    · apply LinearMap.ext
      intro v
      change t.r ((y * s.proj * x) (t.i v)) = v
      rw [hy]
      change t.r (t.i (t.r (t.i v))) = v
      rw [t.left, t.left]
    · apply LinearMap.ext
      intro u
      change s.r ((x * t.proj * y) (s.i u)) = u
      rw [hx]
      change s.r (s.i (s.r (s.i u))) = u
      rw [s.left, s.left]
  · rintro ⟨f⟩
    refine ⟨s.i.comp (f.symm.toLinearMap.comp t.r), t.i.comp (f.toLinearMap.comp s.r), ?_, ?_⟩
    all_goals
      apply LinearMap.ext
      intro m
      simp only [proj, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, t.left, s.left,
        f.symm_apply_apply, f.apply_symm_apply]

end Retract

end Actual

end LieVertices

end
end CommutingLifts
