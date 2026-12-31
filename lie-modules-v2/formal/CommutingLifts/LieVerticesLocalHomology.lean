module
public import CommutingLifts.LieVerticesHomotopy
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Localize a split endomorphism algebra all the way to homology of the fixed-coordinate complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module

namespace FixedMatrix

open Differential

variable {p : ℕ} [Fact p.Prime] {G X K A : Type}
    [Group G] [Fintype G] [Fintype X] [DecidableEq X] [Field K] [CharP K p]
    [Ring A] [MulSemiringAction G A] {P : Subgroup G} [MulAction P X]
    [MulSemiringAction G (Matrix X X K)]
    {d : Matrix X X K} {c : Split d A}

abbrev fixedLinear (P : Subgroup G) {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    [MulAction P X] (m : Matrix X X K) : End K (fixedPoints P X → K) :=
  Matrix.toLinAlgEquiv' (m.submatrix Subtype.val Subtype.val)

def coordinates (hp : IsPGroup p P) (h : Permutes P X K) :
    Brauer P (Matrix X X K) ≃+* End K (fixedPoints P X → K) :=
  (comparison hp h).trans Matrix.toLinAlgEquiv'.toRingEquiv

theorem fixed_sq (hp : IsPGroup p P) (h : Permutes P X K) (s : c.Equivariant P) :
    fixedLinear P d * fixedLinear P d = 0 := by
  change coordinates hp h s.delta * coordinates hp h s.delta = 0
  rw [← map_mul, s.descend.sq, map_zero]

def model (hp : IsPGroup p P) (h : Permutes P X K) (s : c.Equivariant P) :
    Retraction (fixedLinear P d) := (Retraction.exists_retraction (fixed_sq hp h s)).some

/-- The comparison is a ring isomorphism, including in the acyclic case. -/
def localHomology (hp : IsPGroup p P) (h : Permutes P X K) (s : c.Equivariant P) :
    Brauer P A ≃+* End K (Homology (fixedLinear P d)) :=
  s.descend.comparison.symm.trans
    ((onHomotopyEquiv (r := s.delta) (s := fixedLinear P d) (coordinates hp h) rfl).trans
      (model hp h s).evaluation)

theorem fixed_commute (hp : IsPGroup p P) (h : Permutes P X K) (s : c.Equivariant P)
    (x : invariantRing P (Matrix X X K)) (hx : d*x.val = x.val*d) :
    fixedLinear P d * fixedLinear P x.val = fixedLinear P x.val * fixedLinear P d := by
  change coordinates hp h s.delta * coordinates hp h (br P x) =
    coordinates hp h (br P x) * coordinates hp h s.delta
  unfold Split.Equivariant.delta
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg (coordinates hp h) (congrArg (br P) (Subtype.ext hx))

/-- On vectors, apply exactly the matrix of the induced chain map on the
fixed basis. No equivariant choice of a homology section enters this formula. -/
theorem action_on_cycle (hp : IsPGroup p P) (h : Permutes P X K) (s : c.Equivariant P)
    (x : invariantRing P (Matrix X X K)) (hx : d*x.val = x.val*d)
    (v : LinearMap.ker (fixedLinear P d)) :
    localHomology hp h s (br P (fixedMap c.proj s.proj x))
      ((boundaries (fixedLinear P d)).mkQ v) =
      (boundaries (fixedLinear P d)).mkQ ⟨fixedLinear P x.val v.val, by
        change (fixedLinear P d * fixedLinear P x.val) v.val = 0
        rw [LinearMap.congr_fun (fixed_commute hp h s x hx) v.val]
        change fixedLinear P x.val (fixedLinear P d v.val) = 0
        rw [show fixedLinear P d v.val = 0 from v.property, map_zero]⟩ := by
  have hc : s.delta * br P x = br P x * s.delta := by
    unfold Split.Equivariant.delta
    rw [← map_mul, ← map_mul]
    exact congrArg (br P) (Subtype.ext hx)
  let z : cycles s.delta := ⟨br P x, hc⟩
  have he : br P (fixedMap c.proj s.proj x) =
      s.descend.comparison (Ideal.Quotient.mk _ z) := rfl
  rw [he]
  unfold localHomology
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  exact (model hp h s).on_cycles (onCycles (coordinates hp h).toRingHom (show coordinates hp h s.delta = fixedLinear P d from rfl) z) v

end FixedMatrix

end LieVertices

end
end CommutingLifts
