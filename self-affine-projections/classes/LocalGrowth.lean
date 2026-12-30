import LocalTest

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Real

variable {Ω : Type*} {T : Tree Ω} {p q : Ω → ℝ} {X : Ω → ℕ → ℝ}
  {n m L : ℕ} {a : ℝ} {Q : Finset Ω}

namespace Law
variable (h : Law T p q X)
include h

open Growth

theorem terminal (hQ : Q ∈ T.levels n) {δ : ℝ} (U : Test T p q a δ L n Q) :
    ∑ x ∈ Q, quiet X q a L n x * U.u (L-n) x ≤ δ/8 * ∑ x ∈ Q, q x := by
  have hi : L-n ∈ Icc U.start (L-n) :=
    mem_Icc.mpr ⟨by have := U.room; omega, le_rfl⟩
  refine le_trans ?_ U.last
  apply sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_right (h.restrict (T.subset n Q hQ hx) a L n).2
    (U.values _ hi x hx).1

theorem quiet_sum (hQ : Q ∈ T.levels n) {δ : ℝ}
    (U : Test T p q a δ L n Q) :
    ∑ x ∈ Q, quiet X q a L n x ≤ (1-δ/4) * ∑ x ∈ Q, q x := by
  obtain h₀|⟨y,hy⟩ := eq_empty_or_nonempty Q
  · simp [h₀]
  let w := quiet X q a L n
  have hi (x : Ω) (hx : x ∈ Q) :
      w x ≤ w x * (1-U.u U.start x) + w x * U.u (L-n) x +
         ∑ m ∈ Ico U.start (L-n), w x * |U.u (m+1) x - U.u m x| := by
    have hn : 0 ≤ w x := (h.restrict (T.subset n Q hQ hx) a L n).1
    have htel := sum_Ico_sub (fun i => U.u i x) (show U.start ≤ L-n by have := U.room; omega)
    have he : ∑ m ∈ Ico U.start (L-n), (U.u m x - U.u (m+1) x) ≤
        ∑ m ∈ Ico U.start (L-n), |U.u (m+1) x - U.u m x| :=
      sum_le_sum (fun i _ => by rw [abs_sub_comm]; exact le_abs_self _)
    rw [sum_sub_distrib] at he htel
    rw [← mul_sum]
    have hs : U.u U.start x - U.u (L-n) x ≤
        ∑ m ∈ Ico U.start (L-n), |U.u (m+1) x - U.u m x| := by linarith
    linarith [mul_le_mul_of_nonneg_left hs hn]
  have hb := sum_le_sum hi
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s:=Q) (t:=Ico U.start (L-n))] at hb
  dsimp only [w] at hb
  linarith [h.first_estimate hQ hy U, h.fine_estimate hQ hy U, h.terminal hQ U]

theorem local_growth (ha : 0 < a) (hQ : Q ∈ T.levels n) {δ : ℝ}
    (U : Test T p q a δ L n Q) :
    (rate a * (δ/4)) * (∑ x ∈ Q, q x) ≤
      ∑ x ∈ Q, q x * payment (X x) a L n := by
  have he := mul_le_mul_of_nonneg_left (h.quiet_sum hQ U) (rate_pos ha).le
  linarith [decomposition q X a L n Q]

end Law
end Cells
end FlagRecovery.Density
