module
public import CommutingLifts.LieVerticesCountingClassCounts

/-!
# Grouping the fixed-coset sum by literal conjugacy classes
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open MulAction

variable {G X : Type} [Group G] [MulAction G X] {p : ℕ}

def conjugacy (G : Type) [Group G] : Setoid (Subgroup G) where
  r := Conjugate
  iseqv := ⟨fun R => ⟨1,fun x => by simp⟩,fun h => h.symm,fun h k => h.trans k⟩

def representative (R : Subgroup G) :=
  (Quotient.mk (conjugacy G) R).out

theorem representative_conj (R : Subgroup G) :
    Conjugate R (representative R) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (conjugacy G) R)).symm

theorem Conjugate.representative_eq {Q R : Subgroup G} (h : Conjugate Q R) :
    representative Q = representative R := by
  have he : Quotient.mk (conjugacy G) Q = Quotient.mk (conjugacy G) R := Quotient.sound h
  exact congrArg Quotient.out he

variable [Fintype G]

def classes (p : ℕ) (G X : Type) [Group G] [Fintype G] [MulAction G X] :=
  (family p G X).image representative

theorem class_supported {R : Subgroup G} (hR : R ∈ classes p G X) :
    Supported R X p := by
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hR
  exact (representative_conj Q).supported (mem_family.mp hQ)

theorem class_unique {Q : Subgroup G} (hQ : Supported Q X p) :
    ∃! R, R ∈ classes p G X ∧ Conjugate Q R := by
  refine ⟨representative Q,⟨mem_image_of_mem _ (mem_family.mpr hQ),representative_conj Q⟩,?_⟩
  rintro R ⟨hr,h⟩
  obtain ⟨U,_,rfl⟩ := mem_image.mp hr
  exact ((representative_conj U).trans h.symm).representative_eq

variable {ι : Type} [Fintype ι] {Q : ι → Subgroup G} {y : ℕ → ℕ}

omit [Fintype G] in
/-- This identity works with any choice of one representative per supported class. -/
theorem class_sum (hs : ∀ i, Supported (Q i) X p) (D : Finset (Subgroup G))
    (hd : ∀ R, Supported R X p → ∃! U, U ∈ D ∧ Conjugate R U)
    (f : Subgroup G → ℕ) (hf : ∀ R U, Supported R X p → Conjugate R U → f R = f U) :
    (∑ i, f (Q i)) = ∑ U ∈ D, multiplicity Q U * f U := by
  have hu (U : Subgroup G) :
      multiplicity Q U * f U = ∑ i : ι, if Conjugate (Q i) U then f U else 0 := by
    rw [multiplicity,Fintype.card_subtype,← sum_filter,sum_const,smul_eq_mul]
  rw [sum_congr rfl (fun U _ => hu U), sum_comm]
  apply sum_congr rfl
  intro i _
  obtain ⟨R,⟨hr,hc⟩,huniq⟩ := hd (Q i) (hs i)
  rw [sum_eq_single_of_mem R hr,ite_eq_left hc]
  · exact hf (Q i) R (hs i) hc
  · intro U hu' hne
    exact ite_eq_right (fun h => hne (huniq U ⟨hu',h⟩))

theorem Copies.class_formula (h : Copies p X Q y) (hs : ∀ i, Supported (Q i) X p)
    {V : Subgroup G} (hv : Supported V X p) :
    y (height p V) =
      ∑ R ∈ classes p G X, Nat.card (fixedPoints V (G ⧸ R)) *
        multiplicity Q R * size p (height p R - height p V) := by
  let f (R : Subgroup G) := Nat.card (fixedPoints V (G ⧸ R)) * size p (height p R - height p V)
  have hf (R U : Subgroup G) (hR : Supported R X p) (hc : Conjugate R U) :
      f R = f U := by
    simp only [f,hc.fixed hR,hc.level]
  rw [h V hv,class_sum hs (classes p G X) (fun _ => class_unique) f hf]
  apply sum_congr rfl
  intro R _
  dsimp only [f]
  ac_rfl

theorem fixed_of_small [Fact p.Prime] {V R : Subgroup G} (hR : Supported R X p)
    (hlt : height p R < height p V) :
    Nat.card (fixedPoints V (G ⧸ R)) = 0 := by
  rw [fixed_coset_product hR V]
  have hempty : conjugatesAbove R V = ∅ := by
    apply eq_empty_of_forall_notMem
    intro U hu
    obtain ⟨hv,hc⟩ := (mem_filter.mp hu).2
    have he := height_le (hc.supported hR) hv
    rw [hc.level p] at he
    exact hlt.not_ge he
  rw [hempty,card_empty,mul_zero]

/-- The rank-truncated class sum in the triangular system. -/
theorem Copies.class_tri [Fact p.Prime] (h : Copies p X Q y) (hs : ∀ i, Supported (Q i) X p)
    {V : Subgroup G} (hv : Supported V X p) :
    y (height p V) =
      ∑ R ∈ (classes p G X).filter (fun R : Subgroup G => height p V ≤ height p R),
        Nat.card (fixedPoints V (G ⧸ R)) * multiplicity Q R *
          size p (height p R - height p V) := by
  rw [h.class_formula hs hv, sum_filter]
  apply sum_congr rfl
  intro R hr
  split
  · rfl
  next he => rw [fixed_of_small (class_supported hr) (lt_of_not_ge he),zero_mul,zero_mul]

end
end CommutingLifts.LieVertices.Counting
