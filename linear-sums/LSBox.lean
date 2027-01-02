import LSScale

/-! Minkowski sums indexed by a box of monomials. -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

/-- A finite set containing zero, with a quantitative covering by translates. -/
structure Small (X : Finset ℝ) (n : ℕ) : Prop where
  zero : 0 ∈ X
  cover : ∃ S : Finset ℝ, S.card ≤ 2^n ∧ X + X ⊆ X + S

theorem Small.mono {X : Finset ℝ} {n m : ℕ} (h : Small X n) (hn : n ≤ m) :
    Small X m :=
  ⟨h.zero, by
    obtain ⟨S, hS, hs⟩ := h.cover
    exact ⟨S, hS.trans (Nat.pow_le_pow_right (by decide) hn), hs⟩⟩

theorem small_singleton : Small 0 0 := by
  refine ⟨by change (0:ℝ) ∈ ({0} : Finset ℝ); simp, 0, ?_, fun _ hx => hx⟩
  change #({0} : Finset ℝ) ≤ _
  simp

theorem Small.add {X Y : Finset ℝ} {m n : ℕ} (hx : Small X m) (hy : Small Y n) :
    Small (X + Y) (m + n) := by
  obtain ⟨S,hS,hs⟩ := hx.cover
  obtain ⟨T,hT,ht⟩ := hy.cover
  refine ⟨mem_add.mpr ⟨0,hx.zero,0,hy.zero,zero_add _⟩, S + T, ?_, ?_⟩
  · rw [pow_add]
    exact card_add_le.trans (Nat.mul_le_mul hS hT)
  · rw [add_add_add_comm X Y X Y, add_add_add_comm X Y S T]
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨u,hs hu,v,ht hv,rfl⟩

theorem dil_mono (a : ℝ) {X Y : Finset ℝ} (h : X ⊆ Y) : dil a X ⊆ dil a Y :=
  image_mono (fun x => a*x) h

theorem Small.dilate {X : Finset ℝ} {n : ℕ} (hx : Small X n) (a : ℝ) :
    Small (dil a X) n := by
  obtain ⟨S,hS,hs⟩ := hx.cover
  refine ⟨mem_image.mpr ⟨0,hx.zero,mul_zero _⟩, dil a S, card_image_le.trans hS, ?_⟩
  rw [← dil_add, ← dil_add]
  exact dil_mono a hs

/-- One axis of the rectangular box. -/
def axis (a : ℝ) (X : Finset ℝ) : ℕ → Finset ℝ
  | 0 => 0
  | l+1 => X + dil a (axis a X l)

theorem axis_tail (a : ℝ) (X : Finset ℝ) (l : ℕ) :
    axis a X (l+1) = axis a X l + dil (a^l) X := by
  induction l with
  | zero => simp [axis, dil_zero_set, dil_one]
  | succ l ih =>
    rw [axis, ih, dil_add, dil_comp, pow_succ', ← add_assoc, ← ih]
    rfl

theorem axis_add (a : ℝ) (X Y : Finset ℝ) (l : ℕ) :
    axis a (X+Y) l = axis a X l + axis a Y l := by
  induction l with
  | zero => simp [axis]
  | succ l ih =>
    simp only [axis, ih, dil_add]
    exact add_add_add_comm _ _ _ _

theorem dil_axis (a b : ℝ) (X : Finset ℝ) (l : ℕ) :
    dil b (axis a X l) = axis a (dil b X) l := by
  induction l with
  | zero => simp [axis, dil_zero_set]
  | succ l ih =>
    simp only [axis, dil_add]
    rw [← ih, dil_comp, dil_comp, mul_comm a b]

theorem axis_empty (a : ℝ) (l : ℕ) : axis a 0 l = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [axis, ih, dil_zero_set, zero_add]

theorem axis_comm (a b : ℝ) (X : Finset ℝ) (l m : ℕ) :
    axis a (axis b X m) l = axis b (axis a X l) m := by
  induction m with
  | zero => exact axis_empty _ _
  | succ m ih =>
    change axis a (X + dil b (axis b X m)) l =
      axis a X l + dil b (axis b (axis a X l) m)
    rw [axis_add, ← dil_axis, ih]

theorem Small.axis_bound {X : Finset ℝ} {n : ℕ} (h : Small X n) (a : ℝ) (l : ℕ) :
    Small (axis a X l) (n*l) := by
  induction l with
  | zero => exact small_singleton
  | succ l ih =>
    rw [axis_tail, Nat.mul_succ]
    exact ih.add (h.dilate _)

/-- The sides all have length L. The input X holds the scalar digits. -/
def box (L : ℕ) (X : Finset ℝ) : List ℝ → Finset ℝ
  | [] => X
  | a :: as => axis a (box L X as) L

theorem Small.box_bound {X : Finset ℝ} {n : ℕ} (h : Small X n) (L : ℕ)
    (as : List ℝ) : Small (box L X as) (n * L^as.length) := by
  induction as with
  | nil => simpa [box] using h
  | cons a as ih =>
    simpa [box, pow_succ, mul_assoc] using ih.axis_bound a L

theorem axis_box (a : ℝ) (l L : ℕ) (X : Finset ℝ) (as : List ℝ) :
    axis a (box L X as) l = box L (axis a X l) as := by
  induction as with
  | nil => rfl
  | cons b as ih =>
    simp only [box]
    rw [axis_comm, ih]

end LinearSums
