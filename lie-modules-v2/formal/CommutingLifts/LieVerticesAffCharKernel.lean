module
public import CommutingLifts.LieVerticesAffCharQuotient
public import CommutingLifts.LieVerticesAffCharCoordinates
public import CommutingLifts.LieVerticesRelativeRegular
public import CommutingLifts.LieVerticesRelativeReindex

/-!
# The ordinary trace for the character kernel on the actual affine source
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Module
open scoped Flags.Flat.Shift

variable {G V R : Type} [Group G] [AddCommGroup V] [CommRing R] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] (s : Flags.Flat.Shift G V) (hs : Function.Bijective s.move)
    (χ : G →* Rˣ)

open Relative Norms
open scoped TensorProduct Relative.Affine

variable [Finite V]

include hs in
theorem kernel_fixed :
    byKernel (Affine.rep p R s) χ = Affine.fixed p R (hyperplane s χ p) := by
  let e := Equiv.ofBijective _ (restricted_regular (p := p) s hs χ)
  let j : Flags.Flat.Shift χ.ker V := ⟨fun k => s.move k.val,fun k l => s.add _ _⟩
  exact Affine.rep_fixed p R j _ e (fun _ => rfl)

include hs in
theorem kernel_norm [Fintype G] :
    (sub (Affine.rep p R s) χ.ker).norm = Affine.norm p R (hyperplane s χ p) := by
  let e := Equiv.ofBijective _ (restricted_regular (p := p) s hs χ)
  let j : Flags.Flat.Shift χ.ker V := ⟨fun k => s.move k.val,fun k l => s.add _ _⟩
  exact Affine.rep_norm p R j _ e (fun _ => rfl)

variable [IsDomain R] [CharZero R]

include hs in
theorem kernel_image :
    byKernel (Affine.rep p R s) χ = LinearMap.range (Affine.norm p R (hyperplane s χ p)) := by
  rw [kernel_fixed s hs χ,Affine.regular_fixed]
  exact fun _ hz => (mul_eq_zero.mp hz).resolve_left
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

include hs in
theorem kernel_range [Fintype G] :
    byKernel (Affine.rep p R s) χ = LinearMap.range (sub (Affine.rep p R s) χ.ker).norm := by
  rw [kernel_norm s hs χ,kernel_image s hs χ]

def toImage (hs : Function.Bijective s.move) :
    byKernel (Affine.rep p R s) χ ≃ₗ[R] LinearMap.range (Affine.norm p R (hyperplane s χ p)) :=
  LinearEquiv.ofEq _ _ (kernel_image s hs χ)

theorem toImage_at (x : byKernel (Affine.rep p R s) χ) :
    (toImage s χ hs x).val = x.val := Affine.value_eq _ _ _

def toTensor (hs : Function.Bijective s.move) :
    byKernel (Affine.rep p R s) χ ≃ₗ[R]
      Affine.M p R (V ⧸ hyperplane s χ p) ⊗[R] Primal.relative R (hyperplane s χ p) :=
  (toImage s χ hs).trans (Affine.normFactors p R (hyperplane s χ p))

theorem toTensor_move (g : G) (x : byKernel (Affine.rep p R s) χ) :
    toTensor s χ hs (act (Affine.rep p R s) χ g x) =
      TensorProduct.map (Affine.rep p R (quotientShift (p := p) s χ) (g : G ⧸ χ.ker))
        LinearMap.id (toTensor s χ hs x) := by
  let U := hyperplane s χ p
  have he : toImage s χ hs (act (Affine.rep p R s) χ g x) =
      Affine.normTranslation p R U (s.move g⁻¹) (toImage s χ hs x) := by
    apply Subtype.ext
    rw [toImage_at,act_at,Affine.normTranslation_apply,toImage_at]
    rfl
  rw [toTensor,LinearEquiv.trans_apply,he,Affine.factor_rep,Affine.translation_rep,
    Affine.translation_rep,← QuotientGroup.mk_inv]
  rfl

end
end CommutingLifts.LieVertices.AffChar
