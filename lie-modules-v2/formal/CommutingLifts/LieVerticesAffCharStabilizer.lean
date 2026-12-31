module
public import CommutingLifts.LieVerticesRelativeStabilizerAction

/-!
# The homogeneous lift of a linear symmetry fixing the quotient line pointwise
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Relative Primal OrderDual
open scoped Flags.Flat.Shift Relative.Affine

namespace Stabilizer

variable {V : Type} [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (U : Submodule (ZMod p) V) (e : V ≃ₗ[ZMod p] V)
    (he : ∀ v, U.mkQ (e v) = U.mkQ v)

include he in
theorem preserved : U.map e.toLinearMap = U := by
  ext v
  rw [Submodule.mem_map_equiv,← U.ker_mkQ,LinearMap.mem_ker,LinearMap.mem_ker,
    ← he (e.symm v),e.apply_symm_apply]

def ambient (he : ∀ v, U.mkQ (e v) = U.mkQ v) : Affine.Stabilizer p U where
  e := LinearEquiv.prodCongr (LinearEquiv.refl (ZMod p) (ZMod p)) e
  time _ := rfl
  sub := by
    ext x
    rw [Submodule.mem_map_equiv,Affine.mem_direction,Affine.mem_direction]
    change x.1 = 0 ∧ e.symm x.2 ∈ U ↔ x.1 = 0 ∧ x.2 ∈ U
    rw [← Submodule.mem_map_equiv,preserved U e he]

theorem trivial_quotient :
    induced (Affine.lift_surjective p U.mkQ_surjective) rfl
      (ambient U e he).e (ambient U e he).sub =
        LinearEquiv.refl (ZMod p) (ZMod p × (V ⧸ U)) := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := Affine.lift_surjective p U.mkQ_surjective x
  rw [← induced_at]
  exact Prod.ext rfl (he z.2)

theorem on_direction :
    induced (Affine.snd_onto p) (Affine.snd_axis p)
      ((ambient U e he).linear (Affine.into_plane p U)).e
      ((ambient U e he).axis (Affine.into_plane p U)) = e := by
  apply LinearEquiv.ext
  intro v
  let d := ambient U e he
  let m := standard (ZMod p) V
  let π := LinearMap.snd (ZMod p) (ZMod p) V
  have eqn := induced_at (Affine.snd_onto p) (Affine.snd_axis p)
    (d.linear (Affine.into_plane p U)).e (d.axis (Affine.into_plane p U)) (0,v)
  refine eqn.symm.trans ?_
  change π (m.tau le_rfl (-d.offset) (d.e (0,v))) = e v
  rw [m.tau_apply,d.time]
  change π (d.e (0,v) + (0 : ZMod p) • (-d.offset).val) = e v
  rw [zero_smul,add_zero]
  rfl

variable [Finite V]

theorem linear_factor :
    Affine.linearSymmetry p U (ambient U e he) = symmetry e (preserved U e he) := by
  have congrSym (a b : V ≃ₗ[ZMod p] V) (ha : U.map a.toLinearMap = U)
      (hb : U.map b.toLinearMap = U) (hab : a = b) : symmetry a ha = symmetry b hb := by
    subst b
    rfl
  let d := ambient U e he
  exact congrSym _ _ (induced_preserves (Affine.snd_onto p) (Affine.snd_axis p)
    (Affine.snd_direction p U) (d.linear (Affine.into_plane p U)).e
    (d.axis (Affine.into_plane p U)) (Affine.linear_support p U d))
    (preserved U e he) (on_direction U e he)

end Stabilizer

end
end CommutingLifts.LieVertices.AffChar
