module

public import CommutingLifts.LieVerticesYoungEliminate
public import CommutingLifts.LieVerticesYoungDegree

/-!
# The retraction respects the grading
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B D K : Type} [CommRing K] {w : A → Multiset D} {α β : Multiset D} {x : A}

def newWeight (w : A → Multiset D) (x : A) (b : Rest x) :=
  b.2 • w x + w b.1.val

theorem newWeight_up (w : A → Multiset D) (b : Rest x) :
    newWeight w x (up b) = w x + newWeight w x b := by
  simp only [newWeight,up,succ_nsmul]
  ac_rfl

theorem newWeight_zero (w : A → Multiset D) (b : {a : A // a ≠ x}) :
    newWeight w x (b,0) = w b.val := by simp [newWeight]

theorem expand_X_degree (w : A → Multiset D) (b : Rest x) :
    expand x (X K b) ∈ homogeneous K w (newWeight w x b) := by
  obtain ⟨a,i⟩ := b
  induction i with
  | zero => rw [expand_X,adWord,newWeight_zero]; exact X_degree _ _
  | succ i ih =>
    change expand x (X K (up (a,i))) ∈ homogeneous K w (newWeight w x (up (a,i)))
    rw [expand_up,newWeight_up]
    exact degree_bracket (X_degree w _) ih

theorem expand_degree {u : W K (Rest x)} (hu : u ∈ homogeneous K (newWeight w x) α) :
    expand x u ∈ homogeneous K w α := by
  induction hu using span_induction with
  | mem a ha =>
    obtain ⟨v,hv,rfl⟩ := ha
    change degree (newWeight w x) v = α at hv
    subst α
    induction v with
    | nil => rw [nil_eq_one,map_one,← nil_eq_one]; exact word_degree w []
    | cons b v ih =>
      rw [cons_eq_mul,map_mul,degree_cons]
      exact degree_mul (expand_X_degree w b) ih
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul _ _ _ ih => rw [map_smul]; exact smul_mem _ _ ih

theorem raise_degree {u : W K (Rest x)} (hu : u ∈ homogeneous K (newWeight w x) α) :
    raiseIndex u ∈ homogeneous K (newWeight w x) (w x + α) := by
  induction hu using span_induction with
  | mem a ha =>
    obtain ⟨v,hv,rfl⟩ := ha
    change degree (newWeight w x) v = α at hv
    subst α
    induction v with
    | nil => rw [nil_eq_one,raise_one]; exact zero_mem _
    | cons b v ih =>
      rw [cons_eq_mul,raise_cons,degree_cons]
      apply add_mem
      · rw [← add_assoc,← newWeight_up]
        exact degree_mul (X_degree _ _) (word_degree _ _)
      rw [add_left_comm]
      exact degree_mul (X_degree _ _) ih
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul _ _ _ ih => rw [map_smul]; exact smul_mem _ _ ih

theorem compress_degree {u : W K A} (hu : u ∈ homogeneous K w α) :
    compress x u ∈ homogeneous K (newWeight w x) α := by
  induction hu using span_induction with
  | mem a ha =>
    obtain ⟨v,hv,rfl⟩ := ha
    change degree w v = α at hv
    subst α
    induction v with
    | nil => rw [nil_eq_one,compress_one,← nil_eq_one]; exact word_degree _ []
    | cons b v ih =>
      rw [cons_eq_mul,degree_cons]
      by_cases h : b = x
      · subst b
        rw [compress_pivot]
        exact raise_degree ih
      rw [compress_other h]
      have hc := X_degree (K := K) (newWeight w x) ((⟨b,h⟩,0) : Rest x)
      rw [newWeight_zero] at hc
      exact degree_mul hc ih
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul _ _ _ ih => rw [map_smul]; exact smul_mem _ _ ih

end
end CommutingLifts.LieVertices.Young
