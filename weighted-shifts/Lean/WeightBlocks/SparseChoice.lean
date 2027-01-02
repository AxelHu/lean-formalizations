module
public import WeightBlocks.Move

/-!
# An interior support with at most as many columns as rows
-/

@[expose] public section
namespace WeightBlocks.Reduce
noncomputable section
open Finset

variable {C I : Type*} [Fintype C] [Fintype I]
variable {x : C → ℝ} {b : C → ℕ}

def Inside (b : C → ℕ) (x : C → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ b i

def Preserves (A : C → I → ℝ) (x y : C → ℝ) : Prop :=
  ∀ j, ∑ i, y i * A i j = ∑ i, x i * A i j

theorem shrink (A : C → I → ℝ) (hx : Inside b x)
    (hs : Fintype.card I < (free b x).card) :
    ∃ y, Inside b y ∧ Preserves A x y ∧ (∑ i, y i) ≤ (∑ i, x i) ∧
      (free b y).card < (free b x).card := by
  classical
  obtain ⟨d,hd,⟨i,hi⟩,he,hc⟩ := direction A (free b x) hs
  let D : Finset C := {i | d i ≠ 0}
  have hn : D.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hj'⟩ := D.exists_min_image (fun k => time (b k) (x k) (d k)) hn
  have hjn : d j ≠ 0 := (mem_filter.mp hj).2
  have hif := hd j hjn
  have hf := (mem_filter.mp hif).2
  obtain ⟨hp,hz⟩ := time_spec hf.1 hf.2 hjn
  let τ := time (b j) (x j) (d j)
  let y (i : C) := x i + τ * d i
  have holds (i : C) (h : i ∉ free b x) : y i = x i := by
    simp only [y, show d i = 0 by exact Classical.byContradiction fun z => h (hd i z),
      mul_zero, add_zero]
  have hsub : free b y ⊆ free b x := by
    intro k hk
    by_contra hg
    apply hg
    rw [free, mem_filter, ← holds k hg]
    exact mem_filter.mp hk
  have hout : j ∉ free b y := by
    intro h
    change y j = 0 ∨ y j = b j at hz
    have hjb := (mem_filter.mp h).2
    exact hz.elim hjb.1.ne' hjb.2.ne
  refine ⟨y, ?_, ?_, ?_, card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨j,hif,hout⟩)⟩
  · intro k
    rcases eq_or_ne (d k) 0 with h|h
    · simpa only [y,h,mul_zero,add_zero] using hx k
    exact move_inside (hx k).1 (hx k).2 hp.le (hj' k (mem_filter.mpr ⟨mem_univ _, h⟩))
  · intro k
    simp only [y, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, he, mul_zero, add_zero]
  · simp only [y, sum_add_distrib, ← mul_sum]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.le hc)

theorem sparse (A : C → I → ℝ) (hx : Inside b x) :
    ∃ y, Inside b y ∧ Preserves A x y ∧ (∑ i, y i) ≤ (∑ i, x i) ∧
      (free b y).card ≤ Fintype.card I := by
  classical
  let P (k : ℕ) := ∃ y, Inside b y ∧ Preserves A x y ∧
    (∑ i, y i) ≤ (∑ i, x i) ∧ (free b y).card = k
  have hp : ∃ k, P k := ⟨_,x,hx,fun _ => rfl,le_rfl,rfl⟩
  obtain ⟨y,hy,he,hc,hs⟩ := Nat.find_spec hp
  refine ⟨y,hy,he,hc,?_⟩
  by_contra! h
  obtain ⟨z,hz,he',hc',hs'⟩ := shrink A hy h
  have hm := Nat.find_min' hp (m:=(free b z).card)
    ⟨z,hz,fun i => (he' i).trans (he i),hc'.trans hc,rfl⟩
  omega

end
end WeightBlocks.Reduce
