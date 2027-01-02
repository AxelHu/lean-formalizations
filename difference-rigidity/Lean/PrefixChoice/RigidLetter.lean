module
public import PrefixChoice.RigidReadout

/-!
# Detecting row classes from the surviving values at one
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open Polynomial

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι]

variable {T : Channel ι 𝕜} {J Ω : Type} [Fintype J]

namespace Readout

variable (R : Readout T J Ω)

theorem coincide (f : J) (x y : ι) :
    eval 1 (R.kernel f x y) ≠ 0 ↔ R.kernel f x = R.kernel f y := by
  obtain ⟨⟨i,j⟩,h,rfl,rfl⟩ := R.apart x y
  change i ≠ j at h
  change eval 1 (R.kernel f (R.letter i) (R.letter j)) ≠ 0 ↔
    R.kernel f (R.letter i) = R.kernel f (R.letter j)
  constructor
  · intro h0
    funext z
    obtain ⟨k,rfl,h₁,h₂⟩ := R.fresh z i j
    rw [← R.descends f h] at h0
    rw [← R.descends f h₁.symm,← R.descends f h₂.symm]
    exact R.third f i j k h h₁.symm h₂.symm h0
  intro he
  obtain ⟨k,hk,h₁,_⟩ := R.fresh (R.letter j) j j
  rw [he]
  have hh := R.repeat_nonzero f h₁ hk
  rwa [R.descends f h₁,hk] at hh

abbrev Label (f : J) := ↥(Set.range (R.kernel f))

def atLetter (x : ι) (f : J) : R.Label f := Set.rangeFactorization (R.kernel f) x

theorem label_onto (f : J) : Function.Surjective (fun x => R.atLetter x f) :=
  Set.rangeFactorization_surjective

theorem label_eq (f : J) (x y : ι) :
    R.atLetter x f = R.atLetter y f ↔ eval 1 (R.kernel f x y) ≠ 0 :=
  Subtype.ext_iff.trans (R.coincide f x y).symm

def value (f : J) (a b : R.Label f) : 𝕜[X] :=
  a.val (Function.surjInv (R.label_onto f) b)

theorem value_letter (f : J) (x y : ι) :
    R.value f (R.atLetter x f) (R.atLetter y f) = R.kernel f x y := by
  have he := Function.surjInv_eq (R.label_onto f) (R.atLetter y f)
  let w := Function.surjInv (R.label_onto f) (R.atLetter y f)
  have hw : R.kernel f w = R.kernel f y := congrArg Subtype.val he
  change R.kernel f x w = _
  rw [R.symmetric f x w,hw,R.symmetric f y x]

def axes : Coordinates T R.Label where
  address := R.atLetter
  scalar := R.scalar
  entry := R.value
  eqn x y := by rw [R.expression x y]; simp only [R.value_letter]
  zeros f a b h := by
    obtain ⟨x,rfl⟩ := R.label_onto f a
    obtain ⟨y,rfl⟩ := R.label_onto f b
    rw [R.value_letter]
    exact by_contra fun he => h ((R.label_eq f x y).mpr he)

variable [CharZero 𝕜] [Infinite 𝕜] [Nonempty ι]

/-- Evaluation at one on pairs of distinct arm ends identifies
the individual coordinates. All choices occur simultaneously. -/
theorem decode :
    ∃ e : ι ≃ ∀ f, R.Label f, ∀ f i j, i ≠ j →
      (e (R.letter i) f = e (R.letter j) f ↔ eval 1 (R.pair f i j) ≠ 0) := by
  have hb : Function.Bijective R.atLetter := R.axes.full R.label_onto
  refine ⟨Equiv.ofBijective _ hb, fun f i j h => ?_⟩
  rw [R.descends f h]
  exact R.label_eq _ _ _

end Readout

end PrefixChoice.Rigid
