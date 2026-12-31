module
public import CommutingLifts.LieVerticesLocalDefectSplit
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Fibers of the torsion submodule at an embedding and at a zero of the parameter
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalDefect
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

open scoped nonZeroDivisors

variable (K : Type) [Field K] [Algebra R K] (hK : Function.Injective (algebraMap R K))

include hK in
theorem generic_vanish [IsDomain R] (z : K ⊗[R] Submodule.torsion R A) : z = 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [hx,hy,zero_add]
  | tmul u t =>
    obtain ⟨a,ha⟩ := @Submodule.torsion_isTorsion R A _ _ _ t
    have hne : algebraMap R K a.val ≠ 0 :=
      (map_ne_zero_iff _ hK).mpr (nonZeroDivisors.ne_zero a.property)
    have hz : a.val • t = 0 := ha
    have h : algebraMap R K a.val • (u ⊗ₜ[R] t) = 0 := by
      rw [IsScalarTower.algebraMap_smul K,← TensorProduct.tmul_smul,hz,TensorProduct.tmul_zero]
    exact (smul_eq_zero.mp h).resolve_left hne

include hK in
theorem generic_rank [IsDomain R] :
    finrank K (K ⊗[R] Submodule.torsion R A) = 0 := by
  have : Subsingleton (K ⊗[R] Submodule.torsion R A) :=
    ⟨fun a b => (generic_vanish K hK a).trans (generic_vanish K hK b).symm⟩
  exact Module.finrank_zero_of_subsingleton

variable (k : Type) [Field k] [Algebra R k] (π : R) (hπ : algebraMap R k π = 0)

def cyclic (hπ : algebraMap R k π = 0) :
    k ⊗[R] (R ⧸ Ideal.span {π}) ≃ₗ[k] k := by
  have hz : (Ideal.span {π}).map (algebraMap R k) = ⊥ := by
    rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_eq_bot,hπ]
  exact (Ideal.quotMapEquivTensorQuot (I := Ideal.span {π}) k).symm.trans
    (Submodule.quotEquivOfEqBot _ hz)

variable {d : ℕ}

def special (hπ : algebraMap R k π = 0)
    (e : Submodule.torsion R A ≃ₗ[R] (Fin d → R ⧸ Ideal.span {π})) :
    k ⊗[R] Submodule.torsion R A ≃ₗ[k] (Fin d → k) :=
  (LinearEquiv.baseChange R k _ _ e).trans
    ((TensorProduct.piRight R k k (fun _ : Fin d => R ⧸ Ideal.span {π})).trans
      (LinearEquiv.piCongrRight fun _ => cyclic k π hπ))

include hπ in
theorem special_rank (e : Submodule.torsion R A ≃ₗ[R] (Fin d → R ⧸ Ideal.span {π})) :
    finrank k (k ⊗[R] Submodule.torsion R A) = d := by
  rw [(special k π hπ e).finrank_eq,Module.finrank_pi,Fintype.card_fin]

end
end CommutingLifts.LieVertices.LocalDefect
