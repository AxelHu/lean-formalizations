import QuietMass

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Growth Real

variable {Ω : Type*} {T : Tree Ω} {p q : Ω → ℝ} {X : Ω → ℕ → ℝ}
  {n m L M : ℕ} {a δ : ℝ} {Q : Finset Ω}

/-- Cumulative error charged with the allowed density growth. -/
def variation (p : Ω → ℝ) (Q : Finset Ω) (a : ℝ) (M J : ℕ)
    (u : ℕ → Ω → ℝ) : ℝ :=
  ∑ m ∈ Ico M J, exp ((m+1:ℕ)*a) *
    ∑ x ∈ Q, p x * |u (m+1) x - u m x|

structure Test (T : Tree Ω) (p q : Ω → ℝ) (a δ : ℝ) (L n : ℕ)
    (Q : Finset Ω) where
  start : ℕ
  room : n + start ≤ L
  u : ℕ → Ω → ℝ
  atom : ∀ i ∈ Icc start (L-n), T.At (n+i) (u i)
  values : ∀ i ∈ Icc start (L-n), ∀ x ∈ Q, u i x ∈ Set.Icc (0:ℝ) 1
  mean : exp (start*a) * (∑ x ∈ Q, p x * (1 - u start x)) ≤
    (1-δ/2) * ∑ x ∈ Q, p x
  fine : variation p Q a start (L-n) u ≤ δ/8 * ∑ x ∈ Q, p x
  last : (∑ x ∈ Q, q x * u (L-n) x) ≤ δ/8 * ∑ x ∈ Q, q x

namespace Law
variable (h : Law T p q X)
include h

theorem first_estimate (hQ : Q ∈ T.levels n) {y : Ω} (hy : y ∈ Q)
    (U : Test T p q a δ L n Q) :
    ∑ x ∈ Q, quiet X q a L n x * (1-U.u U.start x) ≤
       (1-δ/2) * ∑ x ∈ Q, q x := by
  have hi : U.start ∈ Icc U.start (L-n) :=
    mem_Icc.mpr ⟨le_rfl, by have := U.room; omega⟩
  have hb := h.local_bound ((U.atom _ hi).comp (fun v => 1-v))
    (fun x hx => sub_nonneg.mpr (U.values _ hi x hx).2) hQ hy a U.room
  have hs := mul_le_mul_of_nonneg_right U.mean (h.unit (T.subset n Q hQ hy) n).1
  rw [h.balance n Q hQ y hy]
  exact hb.trans (by linarith)

theorem fine_estimate (hQ : Q ∈ T.levels n) {y : Ω} (hy : y ∈ Q)
    (U : Test T p q a δ L n Q) :
    ∑ m ∈ Ico U.start (L-n), ∑ x ∈ Q, quiet X q a L n x *
      |U.u (m+1) x - U.u m x| ≤ δ/8 * ∑ x ∈ Q, q x := by
  have hp (m : ℕ) (hm : m ∈ Ico U.start (L-n)) :
      ∑ x ∈ Q, quiet X q a L n x * |U.u (m+1) x - U.u m x| ≤
        (exp ((m+1:ℕ)*a) * ∑ x ∈ Q, p x * |U.u (m+1) x - U.u m x|) * X y n := by
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hm
    have h₃ := U.atom m (mem_Icc.mpr ⟨h₁, h₂.le⟩)
    have h₄ := U.atom (m+1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have ho := h₄.pair (h₃.mono (by omega)) (fun x u => |x-u|)
    have he := h.local_bound ho (fun _ _ => abs_nonneg _) hQ hy a (by omega : n+(m+1) ≤ L)
    exact he.trans (by apply le_of_eq; ring)
  have hh := sum_le_sum hp
  rw [← sum_mul] at hh
  have ht := mul_le_mul_of_nonneg_right U.fine (h.unit (T.subset n Q hQ hy) n).1
  rw [h.balance n Q hQ y hy]
  exact hh.trans (ht.trans (by apply le_of_eq; ring))

end Law
end Cells
end FlagRecovery.Density
