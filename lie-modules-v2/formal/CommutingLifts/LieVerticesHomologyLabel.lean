module
public import CommutingLifts.LieVerticesPermuted

/-!
# Homology labels and the cancellation of a common one-dimensional character
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential Actual

namespace FlagAction

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K]

local notation "M" => Matrix X X K

variable {d : Matrix X X K} {A : Type} [AddCommGroup A] [Module K A]

def lin (x : M) : End K (X → K) := Matrix.toLinAlgEquiv' x

theorem lin_sq (sq : d*d = 0) : lin d * lin d = 0 :=
  (map_mul (Matrix.toLinAlgEquiv' (n := X) (R := K)) _ _).symm.trans
    ((congrArg lin sq).trans (map_zero Matrix.toLinAlgEquiv'))

def actHom (sq : d*d = 0) (b : Homology (lin d) ≃ₗ[K] A) :
    Homotopy d ≃+* End K A :=
  ((onHomotopyEquiv Matrix.toLinAlgEquiv'.toRingEquiv (show _ = lin d from rfl)).trans
    (Retraction.exists_retraction (lin_sq sq)).some.evaluation).trans b.conjRingEquiv

def read (sq : d*d = 0) (b : Homology (lin d) ≃ₗ[K] A) :
    cycles d →+* End K A := Inverses.name (actHom sq b)

theorem preserves (x : cycles d) (v : LinearMap.ker (lin d)) :
    lin x.val v.val ∈ LinearMap.ker (lin d) := by
  change lin d (lin x.val v.val) = 0
  rw [← mul_apply_eq_comp]
  have he : lin d * lin x.val = lin x.val * lin d := by
    unfold lin
    rw [← map_mul,← map_mul,cycle]
  rw [he,mul_apply_eq_comp,show lin d v.val = 0 from v.property,map_zero]

theorem read_mk (sq : d*d = 0) (b : Homology (lin d) ≃ₗ[K] A)
    (x : cycles d) (v : LinearMap.ker (lin d)) :
    read sq b x (b ((boundaries _).mkQ v)) =
      b ((boundaries _).mkQ ⟨lin x.val v.val,preserves x v⟩) := by
  let r := (Retraction.exists_retraction (lin_sq sq)).some
  let y := onCycles Matrix.toLinAlgEquiv'.toRingHom (show _ = lin d from rfl) x
  change b (r.evaluate y (b.symm (b ((boundaries _).mkQ v)))) = _
  rw [b.symm_apply_apply,r.on_cycles]
  rfl

variable {H' : Type} [Group H'] [Module (MonoidAlgebra K H') A]
    [IsScalarTower K (MonoidAlgebra K H') A]

theorem scalars {T U : End K A} (g : H') {c : K} (hc : c ≠ 0)
    (h : T * (c • act K H' A g) = (c • act K H' A g) * U) : T = g • U := by
  rw [mul_smul_comm,smul_mul_assoc] at h
  have ht : T * act K H' A g = act K H' A g * U := by
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using congrArg (c⁻¹ • ·) h
  change T = act K H' A g * U * act K H' A g⁻¹
  rw [← ht,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem read_move (sq : d*d = 0) (b : Homology (lin d) ≃ₗ[K] A)
    (σ : X ≃ X) (h : ∀ i j, d (σ i) (σ j) = d i j)
    (g : H') (ha : ∃ c : K, c ≠ 0 ∧ read sq b (cyclePerm σ h) = c • act K H' A g)
    (x y : cycles d) (he : ∀ i j, y.val (σ i) (σ j) = x.val i j) :
    read sq b y = g • read sq b x := by
  obtain ⟨c,hc,hc'⟩ := ha
  apply scalars g hc
  rw [← hc',← map_mul,← map_mul]
  exact congrArg (read sq b) (Subtype.ext (transported σ he))

end FlagAction

end LieVertices

end
end CommutingLifts
