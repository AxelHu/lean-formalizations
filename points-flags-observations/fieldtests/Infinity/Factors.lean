import Infinity.Indices

/-! # The two consecutive linear exterior actions -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity
open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

section Entries

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A}
  {J K : Type*} [Fintype J] [Fintype K] {d n : ℕ}

/-- The linear part in homogeneous coordinates with height first. -/
def linear (M : Square (Fin (d+1))) : Square (Fin d) :=
  M.submatrix Fin.succ Fin.succ

theorem lower_entries (M : Square (Fin (d+1))) (s r : Slots d n) :
    compound n M (skip s) (skip r) = compound n (linear M) s r := by
  rw [coefficient,coefficient]
  congr 1
  ext i j
  change M (slot (skip s) j) (slot (skip r) i) = M (slot s j).succ (slot r i).succ
  rw [slot_skip,slot_skip]

theorem first_row {M : Square (Fin (d+1))}
    (h : coord 0 ᵥ* M = coord 0) (j : Fin (d+1)) :
    M 0 j = if j = 0 then 1 else 0 := by
  rw [← at_coord 0 j]
  simpa [coord] using congrFun h j

theorem mixed_entries {M : Square (Fin (d+1))}
    (h : coord 0 ᵥ* M = coord 0) (s : Slots d n) (r : Slots (d+1) (n+1))
    (hr : 0 ∉ r.val) : compound (n+1) M (includeZero s) r = 0 := by
  rw [coefficient]
  apply det_eq_zero_of_column_eq_zero 0
  intro i
  change M (slot (includeZero s) 0) (slot r i) = 0
  rw [slot_front,first_row h,if_neg]
  intro he
  exact hr ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨i,he⟩)

theorem upper_entries {M : Square (Fin (d+1))}
    (h : coord 0 ᵥ* M = coord 0) (s r : Slots d n) :
    compound (n+1) M (includeZero s) (includeZero r) =
      compound n (linear M) s r := by
  rw [coefficient,coefficient,det_succ_column_zero,Fin.sum_univ_succ]
  have hz (i : Fin n) : M (slot (includeZero s) 0) (slot (includeZero r) i.succ) = 0 := by
    rw [slot_front,slot_after,first_row h,if_neg (Fin.succ_ne_zero _)]
  have h₁ : M (slot (includeZero s) 0) (slot (includeZero r) 0) = 1 := by
    rw [slot_front,slot_front,first_row h,if_pos rfl]
  unfold slot at hz h₁
  simp only [of_apply,hz,h₁,mul_zero,zero_mul,Finset.sum_const_zero,
    add_zero,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
  congr 1
  ext i j
  change M (slot (includeZero s) j.succ) (slot (includeZero r) i.succ) =
    M (slot s j).succ (slot r i).succ
  rw [slot_after,slot_after]

end Entries

section Rows

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A}
  {J K : Type*} [Fintype J] [Fintype K] {d n : ℕ}

theorem support {x : Slots (d+1) n → ℝ} :
    x ∈ far n 0 ↔ ∀ s : Slots (d+1) n, 0 ∈ s.val → x s = 0 := by
  rw [mem_far,split,axis]
  have eval (s : Slots (d+1) n) :
      (Matrix.diagonal (fun r : Slots (d+1) n => if 0 ∈ r.val then (1:ℝ) else 0) *ᵥ x) s =
        if 0 ∈ s.val then x s else 0 := by
    simp [mulVec,dotProduct,diagonal_apply,ite_mul]
  constructor
  · intro h s hs
    simpa [eval,hs] using congrFun h s
  intro h
  funext s
  rw [eval]
  split_ifs with hs
  · exact h s hs
  rfl

theorem read_lower (M : Square (Fin (d+1))) {x : Slots (d+1) n → ℝ} (h : x ∈ far n 0) :
    restrictTo skip (compound n M *ᵥ x) = compound n (linear M) *ᵥ restrictTo skip x := by
  funext s
  symm
  change ∑ r, compound n (linear M) s r * x (skip r) =
    ∑ r, compound n M (skip s) r * x r
  apply Fintype.sum_of_injective skip skip_injective
  · intro r hr
    have h₀ : 0 ∈ r.val := Classical.byContradiction fun hn => hr (skipped r hn)
    rw [support.mp h r h₀,mul_zero]
  intro r
  rw [lower_entries]

theorem read_upper {M : Square (Fin (d+1))} (h : coord 0 ᵥ* M = coord 0)
    (x : Slots (d+1) (n+1) → ℝ) :
    restrictTo includeZero (compound (n+1) M *ᵥ x) =
      compound n (linear M) *ᵥ restrictTo includeZero x := by
  funext s
  symm
  change ∑ r, compound n (linear M) s r * x (includeZero r) =
    ∑ r, compound (n+1) M (includeZero s) r * x r
  apply Fintype.sum_of_injective includeZero include_injective
  · intro r hr
    rw [mixed_entries h s r (fun he => hr (included r he)),zero_mul]
  intro r
  rw [upper_entries h]

end Rows

section Factors

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A}
  {J K : Type*} [Fintype J] [Fintype K] {d n : ℕ}
variable {P : A → Basis (Fin (d+1))}

theorem factors (hr : ∀ᵐ a ∂p, coord 0 ᵥ* (P a).val = coord 0)
    (hl : Irred p (fun a => compound (n+1) (linear (P a).val)))
    (hu : Irred p (fun a => compound n (linear (P a).val))) :
    Factors p P 0 (n+1) := by
  constructor
  · intro S hs hi
    apply hl.between (q := restrictTo skip) (M := fun a => compound (n+1) (P a).val)
      bot_le hs hi
    · intro x hx hq
      change x = 0
      funext s
      by_cases he : 0 ∈ s.val
      · exact support.mp hx s he
      obtain ⟨r,rfl⟩ := skipped s he
      exact congrFun hq r
    exact ae_of_all _ fun a x hx => read_lower _ hx
  intro S hs hi
  apply hu.between (q := restrictTo includeZero) (M := fun a => compound (n+1) (P a).val)
    hs le_top hi
  · intro x _ hq
    apply support.mpr
    intro r hr
    obtain ⟨s,rfl⟩ := included r hr
    exact congrFun hq s
  filter_upwards [hr] with a ha
  exact fun x _ => read_upper ha x

theorem affine_core (hr : ∀ᵐ a ∂p, coord 0 ᵥ* (P a).val = coord 0)
    (hi : Irred p (fun a => linear (P a).val))
    (hn : ∀ x : Fin (d+1) → ℝ, x 0 = 1 → ¬ ∀ᵐ a ∂p, (P a).val *ᵥ x = x) :
    AffineCore p P 0 := by
  refine ⟨hr,?_,hn⟩
  intro S hs he
  apply hi.between (q := restrictTo Fin.succ) (M := fun a => (P a).val) bot_le hs he
  · intro x hx hq
    change x = 0
    funext i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact congrFun hq i
  apply ae_of_all
  intro a x hx
  funext i
  change (∑ j, (P a).val i.succ j * x j) = ∑ j : Fin d, (P a).val i.succ j.succ * x j.succ
  rw [Fin.sum_univ_succ,show x 0 = 0 from hx,mul_zero,zero_add]

end Factors

end LocalTest.Masked.Infinity
end
