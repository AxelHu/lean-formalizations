module
public import CommutingLifts.LieVerticesDadeEquivariant

/-!
# The tensor word as a genuine representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open scoped TensorProduct


structure Space (G K : Type) [Group G] [Field K] where
  V : Type
  [add : AddCommGroup V]
  [moduleK : Module K V]
  ρ : Representation K G V

attribute [scoped instance] Space.add Space.moduleK

def basic (G K : Type) [Group G] [Field K] : Space G K where
  V := K
  ρ := Representation.trivial K G K

def positive (G K X : Type) [Group G] [Field K] [Fintype X] [MulAction G X] : Space G K where
  V := omega K X
  ρ := onKernel G K X

def negative (G K X : Type) [Group G] [Field K] [Fintype X] [MulAction G X] : Space G K where
  V := Dual K (omega K X)
  ρ := (onKernel G K X).dual

namespace Space

def tensor (a b : Space G K) : Space G K where
  V := a.V ⊗[K] b.V
  ρ := a.ρ.tprod b.ρ

variable [DecidableEq X]

def Models (a : Space G K) (c : Box.System G K X) :=
  ∃ e : a.V ≃ₗ[K] c.H, ∀ g : G, ∀ v, c.rep g (e v) = e (a.ρ g v)

theorem Models.iso {a : Space G K} {c : Box.System G K X} (h : a.Models c) :
    Nonempty (a.ρ.asModule ≃ₗ[MonoidAlgebra K G] c.space) := by
  obtain ⟨e,he⟩ := h
  exact Move.equivModule a.ρ c.rep e he

variable {Y : Type} [Fintype Y] [DecidableEq Y] [MulAction G Y]

theorem Models.product {a b : Space G K} {c : Box.System G K X} {d : Box.System G K Y}
    (ha : a.Models c) (hb : b.Models d) {n m : ℤ} (hc : c.At ⊥ n) (hd : d.At ⊥ m) :
    (a.tensor b).Models (c.prod d) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨t,ht⟩ := c.product_action d hc hd
  refine ⟨(TensorProduct.congr u v).trans t,?_⟩
  intro g z
  change (c.prod d).rep g (((TensorProduct.congr u v).trans t) (z : a.V ⊗[K] b.V)) =
    ((TensorProduct.congr u v).trans t) ((a.ρ.tprod b.ρ) g z)
  induction z using TensorProduct.inductionOn with
  | add _ _ e f => simp only [map_add,e,f]
  | tmul x y =>
    rw [Representation.tprod_apply,TensorProduct.map_tmul]
    simp only [LinearEquiv.trans_apply,TensorProduct.congr_tmul,ht,hu,hv]

end Space
end Dade

end LieVertices

end
end CommutingLifts
