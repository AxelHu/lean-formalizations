module
public import CommutingLifts.LieVerticesGreenSample

/-!
# Evaluating all constant fibres and changing domain coordinates.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green

variable {X Z K : Type} [Field K] [Fintype X] [Fintype Z]
    [DecidableEq X] [DecidableEq Z]
    {d : Matrix X X K} {D : Matrix Z Z K}

namespace Window

variable {I S : Type} [Fintype I] [AddCommGroup S] [Module K S] (sq : D*D = 0)
    (sd : d*d = 0) (e : Homology (lin d) ≃ₗ[K] S)

variable (b : Bundle.Blocks D (fun _ : I => d))

def one (i : I) : Window D d :=
  ⟨fun x => b.e ⟨i,x⟩,b.differential i⟩

def family : Homology (lin D) ≃ₗ[K] (I → S) :=
  (b.decompose (retractAt sq) (fun _ => retractAt sd)).trans
    (LinearEquiv.piCongrRight fun _ => e)

theorem family_apply (i : I) (v : Homology (lin D)) :
    family sq sd e b v i = (one b i).eval sq sd e v := rfl

theorem equal {w u : Window D d} (h : ∀ x, w.key x = u.key x) : w = u := by
  cases w
  cases u
  congr
  exact funext h

def changed (w : Window D d) (τ : Equiv.Perm X) (ht : ∀ i j, d (τ i) (τ j) = d i j) :
    Window D d where
  key x := w.key (τ.symm x)
  commutes v := by
    change Move.forward K τ (sample K w.key (lin D v)) =
      lin d (Move.forward K τ (sample K w.key v))
    rw [w.commutes]
    exact (Move.intertwine τ ht _).symm

theorem change_eval (w : Window D d) (τ : Equiv.Perm X)
    (ht : ∀ i j, d (τ i) (τ j) = d i j) (v : Homology (lin D)) :
    (w.changed τ ht).eval sq sd e v = read sd e (cyclePerm τ ht) (w.eval sq sd e v) := by
  have he : cyclePerm (Equiv.refl Z) (d := D) (fun _ _ => rfl) = 1 := by
    apply Subtype.ext
    ext i j
    change (if i = j then (1 : K) else 0) = (1 : Matrix Z Z K) i j
    rw [Matrix.one_apply]
  have h := w.transport sq sd e (w.changed τ ht) (Equiv.refl Z) τ
    (fun _ _ => rfl) ht (fun x => congrArg w.key (τ.symm_apply_apply x).symm) v
  rwa [he,map_one,one_apply_eq_self] at h

end Window
end Green

end LieVertices

end
end CommutingLifts
