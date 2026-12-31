module
public import CommutingLifts.LieVerticesCountingMobius
public import CommutingLifts.LieVerticesCountingMarks

/-!
# Cancellation of all ranks strictly above the cut
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {Q V : Subgroup G} {p b : ℕ}

def stratum (p : ℕ) (G X : Type) [Group G] [Fintype G] [MulAction G X] (b : ℕ) :=
  (family p G X).filter (fun Q : Subgroup G => height p Q = b)

def upper (p : ℕ) (G X : Type) [Group G] [Fintype G] [MulAction G X] (b : ℕ) :=
  (family p G X).filter (fun Q : Subgroup G => b ≤ height p Q)

@[simp] theorem mem_stratum :
    Q ∈ stratum p G X b ↔ Supported Q X p ∧ height p Q = b := by
  rw [stratum,mem_filter,mem_family]

@[simp] theorem mem_upper :
    Q ∈ upper p G X b ↔ Supported Q X p ∧ b ≤ height p Q := by
  rw [upper,mem_filter,mem_family]

theorem height_bot (p : ℕ) (G : Type) [Group G] :
    height p (⊥ : Subgroup G) = 0 := by simp [Shift.height]

variable [hp : Fact p.Prime]

theorem mem_hyperplane (hQ : Supported Q X p) :
    V ∈ hyperplanes p X ⊥ Q ↔ Marks.oneStep p V Q := by
  rw [hyperplanes,mem_filter,mem_proper hQ]
  constructor
  · rintro ⟨⟨_,hlt⟩,h⟩
    exact (height_step hQ hlt.le).mpr (by omega)
  · intro h
    have he := (height_step hQ h.1).mp h
    exact ⟨⟨bot_le,lt_of_le_of_ne h.1 (by rintro rfl; omega)⟩,by omega⟩

theorem incidence (hQ : Supported Q X p) (y : ℕ → ℕ) (b : ℕ) :
    (∑ V ∈ upper p G X b, if Marks.oneStep p V Q then
      (p-1) * size p (height p V) * y (height p V + 1) else 0) =
      if b < height p Q then size p (height p Q) * y (height p Q) else 0 := by
  rw [← sum_filter]
  split
  next h =>
    have hs : ((upper p G X b).filter fun V => Marks.oneStep p V Q) =
        hyperplanes p X ⊥ Q := by
      ext V
      rw [mem_filter,mem_upper,mem_hyperplane hQ]
      refine ⟨And.right,fun ht => ⟨⟨supported_down hQ ht.1,?_⟩,ht⟩⟩
      have := (height_step hQ ht.1).mp ht
      omega
    have he (V : Subgroup G) (hV : V ∈ hyperplanes p X ⊥ Q) :
        (p-1) * size p (height p V) * y (height p V + 1) =
          (p-1) * size p (height p Q - 1) * y (height p Q) := by
      have ht := (mem_hyperplane hQ).mp hV
      rw [(height_step hQ ht.1).mp ht,Nat.add_sub_cancel]
    have hc := hyperplane_count hQ (bot_le : (⊥ : Subgroup G) ≤ Q)
    rw [height_bot,Nat.sub_zero] at hc
    have hrec := size_succ p (height p Q - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ height p Q by omega)] at hrec
    rw [hs,sum_congr rfl he,sum_const,smul_eq_mul,← mul_assoc,← mul_assoc,hc,hrec]
  next h =>
    apply sum_eq_zero
    intro V hV
    obtain ⟨hu,ht⟩ := mem_filter.mp hV
    have := (mem_upper.mp hu).2
    have := (height_step hQ ht.1).mp ht
    omega

theorem expand_row {w : Subgroup G → ℕ} {y : ℕ → ℕ}
    (ht : Triangular p X w y) (hV : Supported V X p) :
    size p (height p V) * y (height p V) = w V * size p (height p V) +
      ∑ Q ∈ family p G X, if Marks.oneStep p V Q then
        (p-1) * size p (height p V) * y (height p V + 1) else 0 := by
  rw [one_step ht hV, mul_add, ← sum_filter, sum_const, smul_eq_mul]
  change _ = _ + (nextLevel p X V).card * _
  ac_rfl

/-- Boundary form of the telescoping law. No bound or vanishing assumption on y is needed. -/
theorem tail {w : Subgroup G → ℕ} {y : ℕ → ℕ} (ht : Triangular p X w y) (b : ℕ) :
    (∑ V ∈ upper p G X b, w V * size p (height p V)) =
      (stratum p G X b).card * size p b * y b := by
  have hn := sum_congr (s₁ := upper p G X b) rfl (fun V hV =>
    expand_row ht (mem_upper.mp hV).1)
  rw [sum_add_distrib,sum_comm (t := family p G X),
    sum_congr (s₁ := family p G X) rfl (fun Q hQ => incidence (mem_family.mp hQ) y b)] at hn
  symm
  apply Nat.add_right_cancel (m := ∑ Q ∈ family p G X, if b < height p Q then
      size p (height p Q) * y (height p Q) else 0)
  rw [← hn, upper, sum_filter, stratum, mul_assoc, ← smul_eq_mul, ← sum_const, sum_filter,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro V _
  rcases lt_trichotomy b (height p V) with h | h | h
  · simp [h,h.le,h.ne']
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne]

end
end CommutingLifts.LieVertices.Counting
