module
public import CommutingLifts.LieVerticesDadeDirect

/-!
# A concrete perfect pairing for the reversed two-term complex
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

variable [DecidableEq X]

variable (r : Retraction (lin (aug X K)ᵀ))

def form : Homology (lin (aug X K)ᵀ) →ₗ[K] Dual K (omega K X) where
  toFun a :=
    { toFun := fun v => ∑ i, r.ι a (Sum.inl i) * v.val i
      map_add' := by intro v w; simp [mul_add,sum_add_distrib]
      map_smul' := by
        intro c v
        simp only [SetLike.val_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_sum]
        exact sum_congr rfl (fun i _ => mul_left_comm _ _ _) }
  map_add' a b := by apply LinearMap.ext; intro v; simp [add_mul,sum_add_distrib]
  map_smul' c a := by apply LinearMap.ext; intro v; simp [mul_sum,mul_assoc]

def point (i j : X) : omega K X :=
  ⟨(Pi.single i (1 : K) : X → K) - Pi.single j (1 : K),by
    change (∑ x, (Pi.single i (1 : K) x - Pi.single j (1 : K) x)) = (0 : K)
    rw [sum_sub_distrib]
    simp [Pi.single_apply]⟩

theorem form_injective [Nonempty X] : Function.Injective (form r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨j⟩ := ‹Nonempty X›
  let w : X ⊕ Unit → K := fun _ => r.ι a (Sum.inl j)
  have hw : lin (aug X K)ᵀ w = r.ι a := by
    funext i
    rcases i with i|⟨⟩
    · rw [dual_side]
      have h := LinearMap.congr_fun ha (point i j)
      change (fun i : X => r.ι a (Sum.inl i)) ⬝ᵥ (Pi.single i 1 - Pi.single j 1) = 0 at h
      rw [dotProduct_sub,dotProduct_single,dotProduct_single,mul_one,mul_one] at h
      exact (sub_eq_zero.mp h).symm
    · rw [dual_bottom,← dual_side (r.ι a) j,r.closed]
      rfl
  let z : LinearMap.ker (lin (aug X K)ᵀ) := ⟨_,r.closed a⟩
  exact (r.retract a).symm.trans ((r.descends z).trans ((Retraction.kernel_mk z).mpr ⟨w,hw⟩))

theorem pairing (w : X ⊕ Unit → K) (hw : lin (aug X K)ᵀ w = 0) (v : omega K X) :
    form r (r.π w) v = ∑ i, w (Sum.inl i) * v.val i := by
  have hh := r.homotopy w
  rw [hw,map_zero,add_zero] at hh
  have h (i : X) : r.ι (r.π w) (Sum.inl i) + r.h w (Sum.inr ()) = w (Sum.inl i) := by
    simpa only [Pi.add_apply,dual_side] using congrFun hh (Sum.inl i)
  have hv : ∑ i, v.val i = 0 := v.property
  simp_rw [← h,add_mul,sum_add_distrib,← mul_sum,hv,mul_zero,add_zero]
  rfl

end Dade

end LieVertices

end
end CommutingLifts
