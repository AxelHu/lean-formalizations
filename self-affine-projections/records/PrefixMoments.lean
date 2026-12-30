import LayerAssembly

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Response.Levels

variable {ι β : Type*} [DecidableEq β]

/-- Total reference mass of a prefix label and its projected t-moment.
At each level the list of labels is a set, so every prefix is paid once. -/
def parent (L : Levels ι β) (s : Finset ι) (p : ι → ℝ) (k : ℕ) (v : β) : ℝ :=
  ∑ i ∈ s with L.code k i = v, p i

def volumeMoment (L : Levels ι β) (s : Finset ι) (p : ι → ℝ) (V : ℕ → β → ℝ)
    (t : ℝ) (k : ℕ) : ℝ :=
  ∑ v ∈ s.image (L.code k), L.parent s p k v ^ t * V k v ^ (1-t)

theorem powers {p V a t : ℝ} (hp : 0 < p) (hV : 0 < V) (ha : 0 ≤ a) :
    p * (a / V * p) ^ (t-1) = a ^ (t-1) * (p ^ t * V ^ (1-t)) := by
  have h := Real.rpow_add hp (t-1) 1
  rw [sub_add_cancel, Real.rpow_one] at h
  rw [Real.mul_rpow (div_nonneg ha hV.le) hp.le, Real.div_rpow ha hV.le,
    show 1 - t = -(t - 1) by ring, Real.rpow_neg hV.le, h, div_eq_mul_inv]
  ring

theorem parent_pos (L : Levels ι β) (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 < p i) (k : ℕ) {v : β} (hv : v ∈ s.image (L.code k)) :
    0 < L.parent s p k v := by
  obtain ⟨i, hi, e⟩ := mem_image.mp hv
  exact sum_pos (fun j hj => hp j (mem_filter.mp hj).1)
    ⟨i, mem_filter.mpr ⟨hi, e⟩⟩

theorem level_moment (L : Levels ι β) (s : Finset ι) {p : ι → ℝ} (k : ℕ)
    (hp : ∀ i ∈ s, 0 < p i) (V : ℕ → β → ℝ) (t : ℝ)
    (vol : ∀ v ∈ s.image (L.code k), 0 < V k v)
    {a : ℝ} (ha : 0 ≤ a) (charge : ∀ i ∈ s, L.fee k i = a / V k (L.code k i)) :
    ∑ i ∈ s, p i * (L.fee k i * L.weight s p k i) ^ (t-1) =
      a ^ (t-1) * L.volumeMoment s p V t k := by
  let f := fun i => p i * (L.fee k i * L.weight s p k i) ^ (t-1)
  change (∑ i ∈ s, f i) = _
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (L.code k) hi) f,
    volumeMoment, mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [← powers (L.parent_pos s hp k hv) (vol v hv) ha]
  change _ = (∑ i ∈ s with L.code k i = v, p i) * _
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  obtain ⟨his, e⟩ := mem_filter.mp hi
  simp only [f, charge i his, weight, group, parent, e]

end Response.Levels

end FlagRecovery.Records
