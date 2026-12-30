import Adjacent

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Fibre
open Real
variable {ι : Type*} {s : Finset ι} {p q : ι → ℝ} {C ε : ℝ}

theorem raw_bounds (hp : Compares s p q C ε) (hq : Compares s q p C ε)
    (hC : 1 ≤ C) {A : Finset ι} (hA : A ⊆ s)
    (hne : 0 < mass q A) (hs : 2 * ε ≤ mass q A) :
    mass q A ≤ (2*C) * mass p A ∧ mass p A ≤ (2*C) * mass q A := by
  have h₁ := hp A hA
  have h₂ := hq A hA
  constructor
  · linarith
  · nlinarith

theorem ratio_logs {x y B : ℝ} (hy : 0 < y) (hB : 0 < B)
    (h : y ≤ B*x ∧ x ≤ B*y) :
    0 < x ∧ |log x - log y| ≤ log B := by
  have hx : 0 < x := pos_of_mul_pos_right (hy.trans_le h.1) hB.le
  refine ⟨hx, abs_le.mpr ?_⟩
  have h₁ := log_le_log hy h.1
  have h₂ := log_le_log hx h.2
  rw [log_mul hB.ne' hx.ne'] at h₁
  rw [log_mul hB.ne' hy.ne'] at h₂
  constructor <;> linarith

/-- Both likelihood costs survive normalization. The small event need
only have a known mass under the net point law. -/
theorem proxy (hp : Compares s p q C ε) (hq : Compares s q p C ε)
    (hC : 1 ≤ C) {A : Finset ι} (hA : A ⊆ s)
    (hn : 0 < mass q A) (hs : 2 * ε ≤ mass q A)
    (pos : ∀ i ∈ s, 0 ≤ q i) :
    0 < mass p A / mass p s ∧
    |log (mass p A / mass p s) - log (mass q A / mass q s)| ≤ 2 * log (2*C) := by
  have he : mass q A ≤ mass q s :=
    sum_le_sum_of_subset_of_nonneg hA (fun i hi _ => pos i hi)
  have hB : 0 < 2*C := by linarith
  obtain ⟨ha, h₁⟩ := ratio_logs hn hB (raw_bounds hp hq hC hA hn hs)
  obtain ⟨hz, h₂⟩ := ratio_logs (hn.trans_le he) hB
    (raw_bounds hp hq hC (Subset.refl s) (hn.trans_le he) (hs.trans he))
  refine ⟨div_pos ha hz, ?_⟩
  rw [log_div ha.ne' hz.ne', log_div hn.ne' (hn.trans_le he).ne']
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end Fibre
end FlagRecovery.Records
