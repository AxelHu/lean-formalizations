import FiniteCells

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

theorem pos {x : Ω} (hx : x ∈ T.root) (hq : 0 < q x) (i : ℕ) :
    0 < X x i := by
  obtain ⟨A, ⟨ha, hxa⟩, _⟩ := T.unique i x hx
  have hb : 0 < ∑ y ∈ A, q y :=
    sum_pos' (fun y hy => h.event y (T.subset i A ha hy)) ⟨x, hxa, hq⟩
  rw [h.balance i A ha x hxa] at hb
  exact pos_of_mul_pos_right hb
    (sum_nonneg (fun y hy => (h.ambient y (T.subset i A ha hy)).le))

theorem unit {x : Ω} (hx : x ∈ T.root) (i : ℕ) : X x i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨A, ⟨ha, hxa⟩, _⟩ := T.unique i x hx
  have hb : 0 ≤ ∑ y ∈ A, q y := sum_nonneg (fun y hy => h.event y (T.subset i A ha hy))
  have hd : ∑ y ∈ A, q y ≤ ∑ y ∈ A, p y :=
    sum_le_sum (fun y hy => h.dominated y (T.subset i A ha hy))
  have hp : 0 < ∑ y ∈ A, p y :=
    sum_pos (fun y hy => h.ambient y (T.subset i A ha hy)) ⟨x, hxa⟩
  rw [h.balance i A ha x hxa] at hb hd
  exact ⟨nonneg_of_mul_nonneg_right hb hp, (mul_le_mul_iff_right₀ hp).mp (by simpa)⟩

theorem change {f : Ω → ℝ} (hf : T.At n f) :
    ∑ x ∈ T.root, q x * f x = ∑ x ∈ T.root, p x * X x n * f x := by
  rw [T.split n, T.split n (fun x => p x * X x n * f x)]
  apply sum_congr rfl
  intro A ha
  obtain hA|⟨y, hy⟩ := eq_empty_or_nonempty A
  · simp [hA]
  have he (x : Ω) (hx : x ∈ A) : f x = f y := hf A ha x hx y hy
  have hv (x : Ω) (hx : x ∈ A) : X x n = X y n := h.constant n A ha x hx y hy
  calc
    _ = ∑ x ∈ A, q x * f y := sum_congr rfl (fun x hx => by rw [he x hx])
    _ = ∑ x ∈ A, p x * X y n * f y := by rw [← sum_mul, ← sum_mul, ← sum_mul, h.balance n A ha y hy]
    _ = _ := sum_congr rfl (fun x hx => by rw [he x hx, hv x hx])

theorem local_change {f : Ω → ℝ} (hf : T.At m f) (hnm : n ≤ m)
    (hQ : Q ∈ T.levels n) :
    ∑ x ∈ Q, q x * f x = ∑ x ∈ Q, p x * X x m * f x := by
  classical
  have ht := h.change (hf.localize hnm hQ)
  simp only [mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr (T.subset n Q hQ)] at ht
  exact ht

theorem inverse (i : ℕ) :
    ∑ x ∈ T.root, q x * (X x i / X x (i+1) - 1) ≤ 0 := by
  have hd := (h.constant i).mono (Nat.le_succ i)
  have hr := hd.pair (h.constant (i+1)) (fun v w => v / w)
  have ho : T.At i (fun _ => 1) := fun _ _ _ _ _ _ => rfl
  have he := h.change ho
  simp only [mul_one] at he
  simp only [mul_sub, mul_one, sum_sub_distrib, sub_nonpos]
  rw [h.change hr, he]
  apply sum_le_sum
  intro x hx
  by_cases hz : X x (i+1) = 0
  · simpa [hz] using mul_nonneg (h.ambient x hx).le (h.unit hx i).1
  · rw [mul_assoc, mul_div_cancel₀ _ hz]

end Law
end Cells
end FlagRecovery.Density
