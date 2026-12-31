module

public import CommutingLifts.LieVerticesYoungCoproduct
public import CommutingLifts.LieVerticesWordSupport

/-!
# Multidegrees on a weighted alphabet
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B D K : Type} [CommRing K] {w : A → Multiset D} {α β : Multiset D} {x : A}

def degree (w : A → Multiset D) (u : List A) := (u.map w).sum

@[simp] theorem degree_nil : degree w [] = 0 := rfl

@[simp] theorem degree_cons (a : A) (u : List A) :
    degree w (a :: u) = w a + degree w u := by simp [degree]

@[simp] theorem degree_append (u v : List A) :
    degree w (u ++ v) = degree w u + degree w v := by simp [degree]

theorem degree_perm {u v : List A} (h : u.Perm v) : degree w u = degree w v :=
  (h.map w).sum_eq

theorem degree_replicate (m : ℕ) (a : A) :
    degree w (List.replicate m a) = m • w a := by simp [degree]

def homogeneous (K : Type) [CommRing K] (w : A → Multiset D) (α : Multiset D) :
    Submodule K (W K A) := span K (letterWord K '' {u | degree w u = α})

def piece (K : Type) [CommRing K] (w : A → Multiset D) (α : Multiset D) :
    Submodule K (W K A) := homogeneous K w α ⊓ primitives K A

/-- The ordinary Lie component, written with left combs. -/
def ordinary (K : Type) [CommRing K] (w : A → Multiset D) (α : Multiset D) :
    Submodule K (W K A) := span K (comb K '' {u | degree w u = α})

theorem word_degree (w : A → Multiset D) (u : List A) :
    letterWord K u ∈ homogeneous K w (degree w u) :=
  subset_span ⟨u,rfl,rfl⟩

theorem X_degree (w : A → Multiset D) (a : A) : X K a ∈ homogeneous K w (w a) := by
  simpa only [degree_cons,degree_nil,add_zero] using word_degree (K := K) w [a]

theorem rearrange_le (w : A → Multiset D) (u : List A) :
    rearrangements K u ≤ homogeneous K w (degree w u) := by
  refine span_le.mpr ?_
  rintro _ ⟨v,hv,rfl⟩
  exact subset_span ⟨v,degree_perm hv,rfl⟩

theorem ordinary_le (K : Type) [CommRing K] (w : A → Multiset D) (α : Multiset D) :
    ordinary K w α ≤ piece K w α := by
  refine span_le.mpr ?_
  rintro _ ⟨u,hu,rfl⟩
  change degree w u = α at hu
  subst α
  exact ⟨rearrange_le w u (comb_mem u),prim_comb u⟩

theorem degree_mul {u v : W K A} (hu : u ∈ homogeneous K w α)
    (hv : v ∈ homogeneous K w β) : u*v ∈ homogeneous K w (α+β) := by
  induction hu,hv using span_induction₂ with
  | mem_mem _ _ ha hb =>
    obtain ⟨a,ha,rfl⟩ := ha
    obtain ⟨b,hb,rfl⟩ := hb
    rw [concat]
    exact subset_span ⟨a ++ b,(degree_append a b).trans (congrArg₂ (·+·) ha hb),rfl⟩
  | zero_left => rw [zero_mul]; exact zero_mem _
  | zero_right => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left _ _ _ _ _ h₁ => rw [Algebra.smul_mul_assoc]; exact smul_mem _ _ h₁
  | smul_right _ _ _ _ _ h₁ => rw [Algebra.mul_smul_comm]; exact smul_mem _ _ h₁

theorem degree_bracket {u v : W K A} (hu : u ∈ homogeneous K w α)
    (hv : v ∈ homogeneous K w β) : bracket u v ∈ homogeneous K w (α+β) := by
  apply sub_mem (degree_mul hu hv)
  rw [add_comm]
  exact degree_mul hv hu

end
end CommutingLifts.LieVertices.Young
