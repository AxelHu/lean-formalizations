module
public import CommutingLifts.LieVerticesRelativeRecursion

/-!
# Permutation tensor blocks and inflation of the quotient factor
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]


open TensorProduct

variable [Fintype (Space K V)]

theorem inflated {R : Type} [CommRing R] (h : U ≤ m.plane) (u : U)
    (f : m.smaller R U) :
    ((m.translation ⟨u.val,h u.property⟩).lower (m.stable h _)).pull R R f = f :=
  m.lower_trivial R h u f

omit [FiniteDimensional K V] [Fintype (Space K V)] in
theorem shift_transitive (H : m.Complements U) (q r : m.plane ⧸ H.val) :
    ∃ v : m.plane, m.shiftLabel U v ⟨H,q⟩ = ⟨H,r⟩ := by
  obtain ⟨v,hv⟩ := H.val.mkQ_surjective (r-q)
  exact ⟨v,by change (⟨H,q + H.val.mkQ v⟩ : m.Labels U) = _; rw [hv,add_sub_cancel]⟩

omit [FiniteDimensional K V] [Fintype (Space K V)] in
theorem shift_fixes (H : m.Complements U) (q : m.plane ⧸ H.val) (v : m.plane) :
    m.shiftLabel U v ⟨H,q⟩ = ⟨H,q⟩ ↔ v ∈ H.val := by
  change (⟨H,q + H.val.mkQ v⟩ : m.Labels U) = ⟨H,q⟩ ↔ _
  simp

abbrev blocks (R : Type) [CommRing R] (U : Submodule K V) :=
  (H : m.Complements U) → ((m.plane ⧸ H.val → R) ⊗[R] m.smaller R U)

variable [(H : m.Complements U) → Fintype (m.plane ⧸ H.val)]

def toBlock (R : Type) [CommRing R] (H : m.Complements U) :
    ((m.plane ⧸ H.val → R) ⊗[R] m.smaller R U) ≃ₗ[R] (m.plane ⧸ H.val → m.smaller R U) :=
  (TensorProduct.comm R _ _).trans (TensorProduct.piScalarRight R R _ _)

theorem toBlock_pure {R : Type} [CommRing R] (H : m.Complements U)
    (f : m.plane ⧸ H.val → R) (a : m.smaller R U) :
    m.toBlock R H (f ⊗ₜ[R] a) = fun q => f q • a := by
  rw [toBlock,LinearEquiv.trans_apply,TensorProduct.comm_tmul,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]

def unpack (R : Type) [CommRing R] (U : Submodule K V)
    [(H : m.Complements U) → Fintype (m.plane ⧸ H.val)] :
    m.blocks R U ≃ₗ[R] (m.Labels U → m.smaller R U) :=
  (LinearEquiv.piCongrRight (fun H : m.Complements U => m.toBlock R H)).trans
    (LinearEquiv.piCurry R (fun (H : m.Complements U) (_ : m.plane ⧸ H.val) =>
      m.smaller R U)).symm

theorem unpack_at {R : Type} [CommRing R] (f : m.blocks R U) (c : m.Labels U) :
    m.unpack R U f c = m.toBlock R c.1 (f c.1) c.2 := rfl

variable [Fintype (m.Complements U)]

theorem sum_pure {R : Type} [CommRing R]
    (f : (H : m.Complements U) → m.plane ⧸ H.val → R) (a : m.Complements U → m.smaller R U) :
    m.sumCosets R U (m.unpack R U (fun H => f H ⊗ₜ[R] a H)) =
      ∑ H, (∑ q, f H q) • a H := by
  change (∑ c, m.unpack R U (fun H => f H ⊗ₜ[R] a H) c) = _
  rw [Fintype.sum_sigma]
  simp_rw [m.unpack_at,m.toBlock_pure,Finset.sum_smul]

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
