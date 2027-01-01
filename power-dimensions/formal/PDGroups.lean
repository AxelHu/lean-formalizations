import PDGreedy

/-! # Transversal inequalities from subadditivity for a prescribed list -/

noncomputable section
open Finset
open scoped Classical

namespace ProductRates

variable {ι κ γ V : Type*} [AddCommMonoid V] {D : V → ℝ}

def countAt (S : Finset ι) (lab : ι → κ) (a : κ) : ℕ :=
  (S.filter fun i => lab i = a).card

theorem count_sum (S : Finset ι) (lab : ι → κ) (v : κ → V) :
    (∑ a ∈ S.image lab, countAt S lab a • v a) = ∑ i ∈ S, v (lab i) := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image lab)
    (g := lab) (fun i hi => mem_image_of_mem lab hi) (fun i => v (lab i))]
  refine sum_congr rfl ?_
  intro a _
  unfold countAt
  rw [← sum_const]
  exact sum_congr rfl fun i hi => congrArg v (mem_filter.mp hi).2.symm

/-- Allocate on the positions of one group. A partial transversal is any subset
on which the label is injective. -/
theorem group_fill (h : Cost D) (S : Finset ι) (lab : ι → κ) (c : κ → V) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ D (c (lab i))) ∧
      (∀ T ⊆ S, Set.InjOn lab T → ∑ i ∈ T, x i ≤ D (∑ a ∈ S.image lab, c a)) ∧
      D (∑ i ∈ S, c (lab i)) ≤ ∑ i ∈ S, x i := by
  obtain ⟨y, hy, ht, hpay⟩ := greedy h (S.image lab) (countAt S lab) c _ le_rfl
  refine ⟨fun i => y (lab i), fun i => hy (lab i), ?_, ?_⟩
  · intro T hT hinj
    rw [← sum_image hinj]
    exact ht _ (image_mono lab hT)
  · rw [count_sum, count_sum] at hpay
    exact hpay

def group (S : Finset ι) (lab : ι → κ) (grp : κ → γ) (g : γ) : Finset ι :=
  S.filter (fun i => grp (lab i) = g)

def caps (S : Finset ι) (lab : ι → κ) (grp : κ → γ)
    (c : κ → V) (F : V → ℝ) (x : ι → ℝ) : Prop :=
  ∀ g, ∀ T ⊆ group S lab grp g, Set.InjOn lab T →
    ∑ i ∈ T, x i ≤ F (∑ a ∈ (group S lab grp g).image lab, c a)

theorem group_sum [Fintype γ] (S : Finset ι) (lab : ι → κ) (grp : κ → γ)
    (v : ι → V) :
    (∑ g : γ, ∑ i ∈ group S lab grp g, v i) = ∑ i ∈ S, v i :=
  sum_fiberwise S (fun i => grp (lab i)) v

/-- In the setting of the set problem the second linear test follows with
the additive choice of the upper loss profile L. -/
theorem all_groups [Fintype γ] (h : Cost D) (S : Finset ι)
    (lab : ι → κ) (grp : κ → γ) (c : κ → V) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ D (c (lab i))) ∧
      caps S lab grp c D x ∧ D (∑ i ∈ S, c (lab i)) ≤ ∑ i ∈ S, x i := by
  have fill (g : γ) := group_fill h (group S lab grp g) lab c
  let y := fun g => (fill g).choose
  let x := fun i => y (grp (lab i)) i
  have eq (g : γ) {T : Finset ι} (ht : T ⊆ group S lab grp g) :
      (∑ i ∈ T, x i) = ∑ i ∈ T, y g i := by
    refine sum_congr rfl ?_
    intro i hi
    have he : grp (lab i) = g := (mem_filter.mp (ht hi)).2
    simp only [x, he]
  refine ⟨x, fun i => (fill _).choose_spec.1 i, ?_, ?_⟩
  · intro g T ht hinj
    rw [eq g ht]
    exact (fill g).choose_spec.2.1 T ht hinj
  · rw [← group_sum S lab grp x, ← group_sum S lab grp (fun i => c (lab i))]
    refine (h.sum_le _ _).trans (sum_le_sum ?_)
    intro g _
    rw [eq g Subset.rfl]
    exact (fill g).choose_spec.2.2

end ProductRates
