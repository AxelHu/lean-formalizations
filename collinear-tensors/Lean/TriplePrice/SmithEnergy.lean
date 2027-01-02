module
public import TriplePrice.MinorEnergy
public import TriplePrice.Corner

/-!
# The threshold energy is the sharp cap

No discrete value group is needed. The two factorizations are the concrete
input from a Smith presentation, with zero rows and columns removed. We use
no ordering of the entries and no formula for determinantal divisors.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open Matrix Finset
open scoped Matrix

variable {R : Type*} [CommRing R] [IsDomain R] {w : Cost R}
variable {m n l : Type*} {c b : ℝ} {M : Matrix m n R}

omit [IsDomain R] in
theorem Cap.transpose (h : Cap w M c b) : Cap w Mᵀ c b := by
  intro ι _ _ s t
  rw [← transpose_submatrix, det_transpose]
  exact h t s

theorem Cap.right [ValuationRing R] [Fintype n] (h : Cap w M c b) (A : Matrix n l R) :
    Cap w (M * A) c b := by
  classical
  intro ι _ _ s t
  have he : (M * A).submatrix s t = M.submatrix s id * A.submatrix id t := rfl
  rw [he, Corner.expand]
  intro hn
  rw [sub_le_comm]
  refine w.lower_sum _ (fun p hp => ?_) hn
  have hd := left_ne_zero_of_mul hp
  have ha := h s p hd
  exact (sub_le_comm.mp ha).trans (w.dvd hp (dvd_mul_right _ _))

theorem Cap.left [ValuationRing R] [Fintype m] (h : Cap w M c b) (A : Matrix l m R) :
    Cap w (A * M) c b := by
  rw [← transpose_transpose (A * M), transpose_mul]
  exact Cap.transpose (Cap.right (Cap.transpose h) Aᵀ)

variable {J : Type} [Fintype J] [DecidableEq J]

def energy {ι : Type*} [Fintype ι] (a : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ i, max (c - a i) 0

theorem diagonal_cap (w : Cost R) (z : J → R) (hz : ∀ j, z j ≠ 0) (c : ℝ) :
    Cap w (diagonal z) c (energy (w.val ∘ z) c) := by
  intro ι _ _ s t hn
  have hs : Function.Injective s := by
    intro i j hij
    by_contra hne
    exact hn (det_zero_of_row_eq hne (by ext k; simp [hij]))
  have he : (diagonal z).submatrix s t =
      diagonal (z ∘ s) * (1 : Matrix J J R).submatrix s t := by
    ext i j
    simp [diagonal_mul, diagonal_apply, Matrix.one_apply, mul_ite]
  have hd : (∏ i, z (s i)) ∣ ((diagonal z).submatrix s t).det := by
    rw [he, det_mul, det_diagonal]
    exact dvd_mul_right _ _
  have hl := w.dvd hn hd
  rw [w.prod _ (fun i => hz (s i))] at hl
  refine (sub_le_sub_left hl _).trans ?_
  have ha : (Fintype.card ι : ℝ) * c - ∑ i, w.val (z (s i)) =
      ∑ i, (c - w.val (z (s i))) := by simp [sum_sub_distrib]
  rw [ha]
  let g := fun j => max (c - w.val (z j)) 0
  calc
    _ ≤ ∑ i, g (s i) := sum_le_sum fun _ _ => le_max_left _ _
    _ = ∑ j ∈ univ.image s, g j := (sum_image hs.injOn).symm
    _ ≤ ∑ j, g j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => le_max_right _ _)
    _ = _ := rfl

theorem energy_le_of_diagonal_cap {z : J → R} (hz : ∀ j, z j ≠ 0)
    (h : Cap w (diagonal z) c b) : energy (w.val ∘ z) c ≤ b := by
  let s := univ.filter fun j => w.val (z j) < c
  let e := fun i : ↥s => i.val
  have he : ((diagonal z).submatrix e e).det = ∏ i : ↥s, z i.val := by
    rw [submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
    rfl
  have hn : ((diagonal z).submatrix e e).det ≠ 0 :=
    he.symm ▸ prod_ne_zero_iff.mpr (fun i _ => hz i.val)
  have hb := h e e hn
  rw [he, w.prod (fun i : ↥s => z i.val) (fun i => hz i.val)] at hb
  have ha : energy (w.val ∘ z) c = ∑ i ∈ s, (c - w.val (z i)) := by
    unfold energy s
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply]
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [ha, ← sum_attach]
  simpa [sum_sub_distrib] using hb

/-- A rectangular integral presentation with a diagonal core. A Smith normal
form gives these two factorizations by inclusion and projection. -/
structure Core [Fintype m] [Fintype n] (M : Matrix m n R) (z : J → R) : Prop where
  nz : ∀ j, z j ≠ 0
  forward : ∃ (L : Matrix m J R) (Q : Matrix J n R), M = L * diagonal z * Q
  reverse : ∃ (L : Matrix J m R) (Q : Matrix n J R), diagonal z = L * M * Q

theorem Core.cap_iff [ValuationRing R] [Fintype m] [Fintype n]
    {z : J → R} (h : Core M z) :
    Cap w M c b ↔ energy (w.val ∘ z) c ≤ b := by
  constructor
  · intro hM
    obtain ⟨L, Q, he⟩ := h.reverse
    apply energy_le_of_diagonal_cap h.nz
    rw [he]
    exact Cap.right (Cap.left hM L) Q
  · intro he
    obtain ⟨L, Q, hf⟩ := h.forward
    rw [hf]
    have hc : Cap w (L * diagonal z * Q) c (energy (w.val ∘ z) c) :=
      Cap.right (Cap.left (diagonal_cap w z h.nz c) L) Q
    intro ι _ _ s t hn
    exact (hc s t hn).trans he

end TriplePrice.Descent
