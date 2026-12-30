import RenewalMatrix

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan

variable {R : Type*} [CommRing R]

theorem from_left (w : ℕ → ℕ → R) (N u n : ℕ) (hn : u+(n+1) ≤ N) :
    product w u (n+1) =
      ∑ k ∈ range (n+1), piece w N u k * product w (u+(k+1)) (n-k) := by
  let i : Fin (N+1) := ⟨u,by omega⟩
  let j : Fin (N+1) := ⟨u+(n+1),by omega⟩
  have hij : i ≠ j := by
    intro he
    have he' := congrArg Fin.val he
    dsimp [i,j] at he'
    omega
  have eq := congrArg (fun M : Mat R N => M i j) (left_mul w N)
  dsimp only at eq
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, if_neg hij, sub_zero] at eq
  change (∑ k : Fin (N+1), part w N u k.val * whole w k.val (u+(n+1))) =
    whole w u (u+(n+1)) at eq
  rw [Fin.sum_univ_eq_sum_range (fun k => part w N u k * whole w k (u+(n+1))),
      whole, if_pos (by omega), Nat.add_sub_cancel_left] at eq
  rw [← eq]
  have sub : Ico (u+1) (u+(n+1)+1) ⊆ range (N+1) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [mem_range]
    omega
  rw [← sum_subset sub (by
    intro k _ hk
    rw [mem_Ico] at hk
    by_cases he : u < k
    · rw [whole, if_neg (by omega), mul_zero]
    rw [part, if_neg he, zero_mul])]
  rw [sum_Ico_eq_sum_range, show u+(n+1)+1-(u+1) = n+1 by omega]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [part, if_pos (by omega), whole, if_pos (by omega),
      show u+1+k-u-1=k by omega, show u+(n+1)-(u+1+k)=n-k by omega,
      show u+1+k = u+(k+1) by omega]

end Scan

end FlagRecovery.Pressure
