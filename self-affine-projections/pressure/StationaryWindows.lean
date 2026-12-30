import TailRenewal

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

variable {a : ℕ → R} {q : ℝ}

variable {p : Law C} {τ : Equiv.Perm (Fin d)}

def homogeneous (p : Law C) (d : ℕ) : Fin d → Law C := fun _ => p

theorem reindex_mean (p : Law C) (τ : Equiv.Perm (Fin d)) (f : Stream C d → R) :
    mean (productLaw (homogeneous p d)) (fun x => f (x ∘ τ)) =
    mean (productLaw (homogeneous p d)) f := by
  apply Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl C))
  intro x
  change (∏ i, p.p (x i)) • f (x ∘ τ) = (∏ i, p.p (x (τ i))) • f (x ∘ τ)
  rw [Equiv.prod_comp τ (fun i => p.p (x i))]

/-- Shift only within the valid part of the sample. For iid arrays τ is
    the cyclic shift by one site including the unused end coordinates. -/
def Shift (w : Stream C d → ℕ → ℕ → R) (n : ℕ) (τ : Equiv.Perm (Fin d)) :=
  ∀ x i, i < n → ∀ k ≤ i+1, w (x ∘ τ) i k = w x (i+1) k

omit [Fintype C] [NormedAlgebra ℝ R] in
theorem shift_product (hw : Shift w n τ) (x : Stream C d) (h : u+k ≤ n) :
    product (w (x ∘ τ)) u k = product (w x) (u+1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [product, product, ih (by omega), hw x _ (by omega) _ (by omega),
      show u+k+1=u+1+k by omega]

omit [Fintype C] [NormedAlgebra ℝ R] in
theorem shift_piece (hw : Shift w n τ) (x : Stream C d) (h : u+k < n) :
    piece (w (x ∘ τ)) (n+1) u k = piece (w x) (n+1) (u+1) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have eq := shift_product hw x (show u+(k+1) ≤ n by omega)
    rw [from_left _ (n+1) _ _ (by omega), from_left (w x) (n+1) _ _ (by omega),
      sum_range_succ, sum_range_succ, Nat.sub_self, product, product, mul_one, mul_one] at eq
    have same : (∑ i ∈ range k, piece (w (x ∘ τ)) (n+1) u i *
        product (w (x ∘ τ)) (u+(i+1)) (k-i)) =
      ∑ i ∈ range k, piece (w x) (n+1) (u+1) i * product (w x) (u+1+(i+1)) (k-i) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [ih i hi (by omega), shift_product hw x (by omega),
        show u+(i+1)+1 = u+1+(i+1) by omega]
    rw [same] at eq
    exact add_left_cancel eq

theorem coeff_from_start (p : Law C) (hw : Shift w n τ)
    (ha : ∀ k ≤ n, mean (productLaw (homogeneous p d))
      (scaledPiece z w (n+1) 0 k) = a k) :
    Coefficients (homogeneous p d) z w (n+1) a := by
  intro u k h
  induction u with
  | zero => exact ha _ (by omega)
  | succ u ih =>
    have eq : scaledPiece z w (n+1) (u+1) k =
        fun x => scaledPiece z w (n+1) u k (x ∘ τ) := by
      funext x
      rw [scaledPiece, scaledPiece, shift_piece hw x (by omega)]
    rw [eq, reindex_mean, ih (by omega)]

theorem shift_ending (p : Law C) (hw : Shift w n τ) (F : ℕ → Stream C d → R)
    (hf : ∀ x, F n (x ∘ τ) = F (n+1) x) (hv : v ≤ n) (z : R) :
    mean (productLaw (homogeneous p d)) (ending z (F n) w v n) =
      blockMean (homogeneous p d) z (F (n+1)) w (n+1) (n-v) := by
  rw [← reindex_mean p τ, blockMean, show n+1-(n-v)=v+1 by omega]
  apply congrArg (mean _)
  funext x
  rw [ending, ending, hf, shift_product hw x (by omega), show n+1-(v+1)=n-v by omega]

end Scan

end FlagRecovery.Pressure
