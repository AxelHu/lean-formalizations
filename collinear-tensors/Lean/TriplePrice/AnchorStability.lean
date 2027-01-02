module
public import TriplePrice.AnchorWindow
public import TriplePrice.PinnedSegment
public import Mathlib.Data.Fintype.BigOperators

/-!
# A dimension-free error bound for a pinned maximal profile

The proof uses one common positive step. There is no compactness, no
convergence in the value group, and no assertion of generic uniqueness of a
pivot. The bound is the sum of the absolute displacements of *all* weights
of all designated anchors.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile
open Finset Function

variable {K ι J L : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The entries s, enumerated by e, are the successive differences of the
weighted minimum valuations of nonzero minors. -/
def Reads (w : Value K) (A : Matrix ι J K) (b : ι → ℝ)
    (e : Fin (Fintype.card ι) ≃ L) (s : L → ℝ) :=
  ∃ p : ℕ → ℝ, (∀ k ≤ Fintype.card ι, Prefix w A b k (p k)) ∧
    ∀ j : Fin (Fintype.card ι), inc p j.val = s (e j)

theorem anchor_speed [Fintype J] [Fintype L] (w : Value K) (A : Matrix ι J K)
    (b d : ι → ℝ) (e : Fin (Fintype.card ι) ≃ L) (x : L → ℝ)
    (hx : Reads w A b e x) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 < t → t ≤ a → ∀ z, Reads w A (line b d t) e z →
      ∑ j, |x j - z j| = t * ∑ i, |d i| := by
  obtain ⟨a, ha, _, hs⟩ := anchor_window w A b d
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨a, ha, ?_⟩
  intro t ht ht' z hz
  obtain ⟨q, hq, hg⟩ := hz
  have h := hs t ht ht' p q hp hq abs
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [← Equiv.sum_comp e (fun j => |x j - z j|)]
  simp only [he, hg, abs_mul, abs_neg, abs_of_pos ht, ← mul_sum] at h
  simpa only [abs_sub_comm] using h

variable {I D : Type*} [Fintype I] [Fintype D]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    [∀ i, OrderTop (A i)]
variable {r s : D → Type*} [∀ i, Fintype (r i)] [∀ i, Fintype (s i)]
    [∀ i, DecidableEq (r i)]

/-- The maps e designate distinct comparison arrows, not distinct underlying
spaces. A reverse anchor can be read on the transpose with weights negated. -/
theorem pinned_stability (w : Value K) (e : D → I) (he : Injective e)
    (M : (a : D) → Matrix (r a) (s a) K)
    (b d : (a : D) → r a → ℝ)
    (o : (a : D) → Fin (Fintype.card (r a)) ≃ A (e a))
    (h x y : (i : I) → A i → ℝ) (z : ℝ → (i : I) → A i → ℝ)
    (hh : ∀ i j, 1 ≤ h i j) (hx : ∀ i, Monotone (x i))
    (hz : ∀ t, 0 < t → t ≤ 1 → ∀ i, Monotone (z t i))
    (hs : ∀ t, 0 < t → t ≤ 1 → supported h x (z t))
    (hc : ∀ t, 0 < t → t ≤ 1 → ∀ i, Segment (x i) (y i) (z t i) t)
    (ha : ∀ a, Reads w (M a) (b a) (o a) (x (e a)))
    (hb : ∀ t, 0 < t → t ≤ 1 → ∀ a,
      Reads w (M a) (line (b a) (d a) t) (o a) (z t (e a))) :
    (∑ a, ∑ j, |d a j|) ≤ defect h x y := by
  classical
  obtain ⟨t, ht, hu, H⟩ := small_common univ
    (fun a => anchor_speed w (M a) (b a) (d a) (o a) (x (e a)) (ha a))
  let F := fun i => ∑ j, |x i j - z t i j|
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = ∑ a, F (e a) := by
      rw [mul_sum]
      exact sum_congr rfl fun a h₁ => (H _ ht le_rfl _ h₁ _ (hb t ht hu a)).symm
    _ = ∑ i ∈ univ.image e, F i := (sum_image he.injOn).symm
    _ ≤ ∑ i, F i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ _ := segment_loss h x y (z t) hh hx (hz t ht hu) ht.le hu
      (hs t ht hu) (hc t ht hu)

end TriplePrice.Profile
