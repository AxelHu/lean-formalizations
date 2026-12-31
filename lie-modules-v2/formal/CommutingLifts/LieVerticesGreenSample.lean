module
public import CommutingLifts.LieVerticesGreenDoubleRead

/-!
# Reading an individual fibre without choosing compatible homology representatives.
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

def sample (K : Type) [Field K] (key : X → Z) : (Z → K) →ₗ[K] (X → K) :=
  LinearMap.pi fun x => LinearMap.proj (key x)

structure Window (D : Matrix Z Z K) (d : Matrix X X K) where
  key : X → Z
  commutes : ∀ v, sample K key (lin D v) = lin d (sample K key v)

theorem permutation_at (s : Equiv.Perm X) (v : X → K) (i : X) :
    lin (perm K s) v (s i) = v i := by
  simp [lin,toLinAlgEquiv'_apply,mulVec,dotProduct,perm,ite_mul]

namespace Window

variable (w : Window D d) (sq : D*D = 0) (sd : d*d = 0)
    {S : Type} [AddCommGroup S] [Module K S] (e : Homology (lin d) ≃ₗ[K] S)

def eval : Homology (lin D) →ₗ[K] S :=
  e.toLinearMap.comp ((retractAt sd).π.comp ((sample K w.key).comp (retractAt sq).ι))

theorem cycle {v : Z → K} (h : lin D v = 0) : lin d (sample K w.key v) = 0 := by
  rw [← w.commutes,h,map_zero]

theorem eval_cycle {v : Z → K} (h : lin D v = 0) :
    w.eval sq sd e ((retractAt sq).π v) = e ((retractAt sd).π (sample K w.key v)) := by
  apply congrArg e
  apply Box.restore (retractAt sq) ((retractAt sd).π.comp (sample K w.key)) _ h
  intro x
  rw [LinearMap.comp_apply,w.commutes,(retractAt sd).kills]

theorem transport (u : Window D d) (σ : Equiv.Perm Z) (τ : Equiv.Perm X)
    (hs : ∀ i j, D (σ i) (σ j) = D i j) (ht : ∀ i j, d (τ i) (τ j) = d i j)
    (he : ∀ x, σ (w.key x) = u.key (τ x)) (v : Homology (lin D)) :
    u.eval sq sd e (read sq (LinearEquiv.refl K _) (cyclePerm σ hs) v) =
      read sd e (cyclePerm τ ht) (w.eval sq sd e v) := by
  let r := retractAt sq
  have h := r.closed v
  have hm : lin D (lin (perm K σ) (r.ι v)) = 0 := preserves (cyclePerm σ hs) ⟨_,h⟩
  have hn : sample K u.key (lin (perm K σ) (r.ι v)) =
      lin (perm K τ) (sample K w.key (r.ι v)) := by
    funext x
    obtain ⟨x,rfl⟩ := τ.surjective x
    rw [permutation_at]
    change lin (perm K σ) _ (u.key (τ x)) = _
    rw [← he,permutation_at]
    rfl
  have hc := read_class sq (LinearEquiv.refl K _) (cyclePerm σ hs) h
  change read sq _ _ (r.π (r.ι v)) = r.π (lin (perm K σ) (r.ι v)) at hc
  rw [r.retract] at hc
  rw [hc,u.eval_cycle _ _ _ hm,hn]
  exact (read_class sd e (cyclePerm τ ht) (w.cycle h)).symm

end Window
end Green

end LieVertices

end
end CommutingLifts
