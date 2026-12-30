import FineError

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Real

variable {Ω : Type*} {T : Tree Ω} {p q : Ω → ℝ} {X : Ω → ℕ → ℝ}
    {a δ C β : ℝ} {M n L : ℕ} {Q : Finset Ω}

/-- All estimates are on the parent cell. The last depth is allowed to
depend on the smallest positive relative mass among the marked cells.
Only exponentially accurate approximation in mean is needed. -/
structure Approx (T : Tree Ω) (p q : Ω → ℝ) (δ C β : ℝ)
    (L n : ℕ) (Q : Finset Ω) where
  v : Ω → ℝ
  u : ℕ → Ω → ℝ
  atom : ∀ m ≤ L-n, T.At (n+m) (u m)
  range : ∀ m ≤ L-n, ∀ x ∈ Q, u m x ∈ Set.Icc (0:ℝ) 1
  zero : ∀ x ∈ Q, 0 < q x → v x = 0
  above : δ * (∑ x ∈ Q, p x) ≤ ∑ x ∈ Q, p x * v x
  avg : ∀ m ≤ L-n, ∑ x ∈ Q, p x * u m x = ∑ x ∈ Q, p x * v x
  error : ∀ m ≤ L-n, (∑ x ∈ Q, p x * |u m x - v x|) ≤
      (C/2) * exp (-(m*β)) * ∑ x ∈ Q, p x

namespace Approx

variable (F : Approx T p q δ C β L n Q)

theorem terminal (h : Law T p q X) (hQ : Q ∈ T.levels n)
    (ht : (C/2) * exp (-(((L-n:ℕ):ℝ)*β)) * (∑ x ∈ Q, p x) ≤
      δ/8 * ∑ x ∈ Q, q x) :
    ∑ x ∈ Q, q x * F.u (L-n) x ≤ δ/8 * ∑ x ∈ Q, q x := by
  refine le_trans ?_ ((F.error _ le_rfl).trans ht)
  apply sum_le_sum
  intro x hx
  have hs := T.subset n Q hQ hx
  have hn := (F.range _ le_rfl x hx).1
  obtain he|hp := (h.event x hs).eq_or_lt
  · rw [← he, zero_mul]
    exact mul_nonneg (h.ambient x hs).le (abs_nonneg _)
  · rw [F.zero x hx hp, sub_zero, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (h.dominated x hs) hn

def test (h : Law T p q X) (hQ : Q ∈ T.levels n) (ch : Choice δ C β a M)
    (hc : 0 < C) (hb : 0 < β) (hr : n+M ≤ L)
    (ht : (C/2) * exp (-(((L-n:ℕ):ℝ)*β)) * (∑ x ∈ Q, p x) ≤
      δ/8 * ∑ x ∈ Q, q x) : Test T p q a δ L n Q where
  start := M
  room := hr
  u := F.u
  atom i hi := F.atom i (mem_Icc.mp hi).2
  values i hi := F.range i (mem_Icc.mp hi).2
  last := F.terminal h hQ ht
  mean := by
    have hp := sum_nonneg (s:=Q) (f:=p)
      (fun x hx => (h.ambient x (T.subset n Q hQ hx)).le)
    simp only [mul_sub, mul_one, sum_sub_distrib, F.avg M (by omega)]
    have hs := mul_le_mul_of_nonneg_left F.above (exp_pos (M*a)).le
    linarith [mul_le_mul_of_nonneg_right ch.base hp]
  fine := by
    have hp (x : Ω) (hx : x ∈ Q) := (h.ambient x (T.subset n Q hQ hx)).le
    exact fine_bound ch hc hb (sum_nonneg hp) (by omega)
      (difference_bound hp hc hb (fun m hm => F.error m (mem_Icc.mp hm).2))

end Approx
end Cells
end FlagRecovery.Density
