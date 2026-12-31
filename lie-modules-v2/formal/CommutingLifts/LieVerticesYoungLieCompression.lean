module

public import CommutingLifts.LieVerticesYoungGradeCompression

/-!
# Ordinary Lie words lift through elimination
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B D K : Type} [CommRing K] {w : A → Multiset D} {α β : Multiset D} {x : A}

theorem X_ordinary (w : A → Multiset D) (a : A) : X K a ∈ ordinary K w (w a) :=
  subset_span ⟨[a],by simp,rfl⟩

theorem ordinary_bracket {u v : W K A} (hu : u ∈ ordinary K w α)
    (hv : v ∈ ordinary K w β) : bracket u v ∈ ordinary K w (α+β) := by
  induction hu,hv using span_induction₂ with
  | mem_mem _ _ ha hb =>
    obtain ⟨a,ha,rfl⟩ := ha
    obtain ⟨b,hb,rfl⟩ := hb
    by_cases he : a = []
    · subst a; simp [bracket,comb]
    refine (span_le.mpr ?_ : span K (comb K '' {t | t.Perm (a ++ b)}) ≤
      ordinary K w (α+β)) (closed a b he)
    rintro _ ⟨v,hv,rfl⟩
    exact subset_span ⟨v,(degree_perm hv).trans
      ((degree_append a b).trans (congrArg₂ (·+·) ha hb)),rfl⟩
  | zero_left => simp [bracket]
  | zero_right => simp [bracket]
  | add_left a b v _ _ _ h₁ h₂ =>
    rw [show bracket (a+b) v = bracket a v + bracket b v by
      simp only [bracket,add_mul,mul_add]; abel]
    exact add_mem h₁ h₂
  | add_right v a b _ _ _ h₁ h₂ =>
    rw [show bracket v (a+b) = bracket v a + bracket v b by
      simp only [bracket,add_mul,mul_add]; abel]
    exact add_mem h₁ h₂
  | smul_left _ _ _ _ _ h₁ =>
    unfold bracket at *
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,← smul_sub]
    exact smul_mem _ _ h₁
  | smul_right _ _ _ _ _ h₁ =>
    unfold bracket at *
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,← smul_sub]
    exact smul_mem _ _ h₁

theorem expand_X_ordinary (w : A → Multiset D) (b : Rest x) :
    expand x (X K b) ∈ ordinary K w (newWeight w x b) := by
  obtain ⟨a,i⟩ := b
  induction i with
  | zero => rw [expand_X,adWord,newWeight_zero]; exact X_ordinary _ _
  | succ i ih =>
    change expand x (X K (up (a,i))) ∈ ordinary K w (newWeight w x (up (a,i)))
    rw [expand_up,newWeight_up]
    exact ordinary_bracket (X_ordinary w _) ih

theorem expand_ordinary {u : W K (Rest x)} (hu : u ∈ ordinary K (newWeight w x) α) :
    expand x u ∈ ordinary K w α := by
  induction hu using span_induction with
  | mem a ha =>
    obtain ⟨v,hv,rfl⟩ := ha
    change degree (newWeight w x) v = α at hv
    subst α
    induction v using List.reverseRecOn with
    | nil => rw [comb,map_zero]; exact zero_mem _
    | append_singleton v b ih =>
      by_cases h : v = []
      · subst v
        rw [List.nil_append,degree_cons,degree_nil,add_zero]
        exact expand_X_ordinary w b
      rw [comb_concat h,bracket,map_sub,map_mul,map_mul,degree_append,
        degree_cons,degree_nil,add_zero]
      exact ordinary_bracket ih (expand_X_ordinary _ _)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul _ _ _ ih => rw [map_smul]; exact smul_mem _ _ ih

end
end CommutingLifts.LieVertices.Young
