module
public import CommutingLifts.LieVerticesGreenChartMoves
public import CommutingLifts.LieVerticesSliceProjectors
public import CommutingLifts.LieVerticesGreenPair
public import CommutingLifts.LieVerticesOrbitSpread

/-!
# Splitting the signed convolution by an equivariant coordinate retract.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Equiv Actual
namespace Green

variable {G I D V K : Type} [Group G] [Group D] [Field K] [AddCommGroup V] [Module K V]

namespace Chart
variable (c : Chart G I D) {ρ : Representation K D V} (χ : D →* K)
    [Fintype D] (b : Frame ρ)
    {Y : Type} [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y]
    [IsScalarTower K (MonoidAlgebra K G) Y]

structure Section (c : Chart G I D) (χ : D →* K) (ρ : Representation K D V)
    (Y : Type) [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y]
    [IsScalarTower K (MonoidAlgebra K G) Y] where
  put : (I → V) →ₗ[K] Y
  get : Y →ₗ[K] (I → V)
  left : ∀ x, get (put x) = x
  put_move : ∀ g x, act K G Y g (put x) = put (c.move χ ρ g x)
  get_move : ∀ g y, get (act K G Y g y) = c.move χ ρ g (get y)

namespace Section

variable {c χ} (z : Section c χ ρ Y)

def projector : invariantRing G (End K Y) :=
  ⟨z.put.comp z.get,Regular.invariant _ (by
    intro g
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply,z.put_move,z.get_move])⟩

omit [Fintype D] in
theorem idempotent : IsIdempotentElem z.projector := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  change z.put (z.get (z.put (z.get y))) = z.put (z.get y)
  rw [z.left]

def inject : Y →ₗ[K] (G → K) := (c.send χ b).comp z.get
def retract : (G → K) →ₗ[K] Y := z.put.comp (c.read χ b)

variable (hs : ∀ d, χ d * χ d = 1)

include hs in
theorem inject_move (g : G) (y : Y) (w : G) :
    z.inject b (act K G Y g y) w = z.inject b y (g⁻¹*w) := by
  rw [inject,LinearMap.comp_apply,z.get_move,c.send_move χ b hs]
  rfl

theorem retract_move (g : G) (f : G → K) :
    z.retract b (fun w => f (g⁻¹*w)) = act K G Y g (z.retract b f) := by
  rw [retract,LinearMap.comp_apply,c.read_move,← z.put_move]
  rfl

include hs in
theorem left_projector (y : Y) :
    z.retract b (z.inject b y) = z.projector.val y :=
  congrArg z.put (c.read_send χ b hs (z.get y))

include hs in
theorem right_projector [DecidableEq D] (f : G → K) (w : G) :
    z.inject b (z.retract b f) w =
      ∑ d : D, b.coeff d * (χ d * f (w * c.inc d)) := by
  rw [inject,retract,LinearMap.comp_apply,LinearMap.comp_apply,z.left]
  exact c.send_read χ b hs f w

end Section
end Chart
end Green

end LieVertices

end
end CommutingLifts
