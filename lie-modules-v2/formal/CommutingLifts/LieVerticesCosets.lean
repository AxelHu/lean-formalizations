module
public import CommutingLifts.LieVerticesFamilies

/-!
# The relative trace and a fixed-coset formula in the Brauer quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A] {P : Subgroup G}

def rep (q : G ⧸ P) : G := (QuotientGroup.mk_surjective q).choose

@[simp] theorem rep_mk (q : G ⧸ P) : QuotientGroup.mk (rep q) = q :=
  (QuotientGroup.mk_surjective q).choose_spec

theorem difference (g : G) : g⁻¹ * rep (g : G ⧸ P) ∈ P :=
  QuotientGroup.eq.mp (rep_mk _).symm

/-- Extend a P-invariant coefficient to the coset space. -/
def translates (x : invariantRing P A) (q : G ⧸ P) : A := rep q • x.val

@[simp] theorem translates_mk (x : invariantRing P A) (g : G) :
    translates x (g : G ⧸ P) = g • x.val := by
  have h := invariant (x := x) (⟨_, difference g⟩ : P)
  rw [Subgroup.smul_def] at h
  calc
    _ = g • ((g⁻¹ * rep (g : G ⧸ P)) • x.val) := by simp [translates, mul_smul]
    _ = g • x.val := congrArg (g • ·) h

theorem translates_family (x : invariantRing P A) : Family G (translates x) := by
  intro g q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  change translates x ((g * h : G) : G ⧸ P) = _
  rw [translates_mk, translates_mk, mul_smul]

variable [Fintype G]

def transfer (P : Subgroup G) (x : invariantRing P A) : invariantRing G A :=
  ⟨∑ q : G ⧸ P, translates x q, (translates_family x).sum_mem⟩

def Traced (P : Subgroup G) (e : invariantRing G A) : Prop :=
  ∃ x, transfer P x = e

theorem transfer_left (a : invariantRing G A) (x : invariantRing P A) :
    transfer P (restrict P a * x) = a * transfer P x := by
  apply Subtype.ext
  change ∑ q : G ⧸ P, rep q • (a.val * x.val) = a.val * ∑ q : G ⧸ P, rep q • x.val
  rw [mul_sum]
  simp only [smul_mul', invariant]

theorem transfer_right (a : invariantRing G A) (x : invariantRing P A) :
    transfer P (x * restrict P a) = transfer P x * a := by
  apply Subtype.ext
  change ∑ q : G ⧸ P, rep q • (x.val * a.val) = (∑ q : G ⧸ P, rep q • x.val) * a.val
  rw [sum_mul]
  simp only [smul_mul', invariant]

theorem Traced.left {e : invariantRing G A} (h : Traced P e) (a : invariantRing G A) :
    Traced P (a * e) := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, transfer_left a x⟩

theorem Traced.right {e : invariantRing G A} (h : Traced P e) (a : invariantRing G A) :
    Traced P (e * a) := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, transfer_right a x⟩

/-- This is the N(P)/P-torsor of fixed cosets. -/
abbrev FixedCosets (P : Subgroup G) := ↥(fixedPoints P (G ⧸ P))

theorem normal_rep (q : FixedCosets P) : rep q.val ∈ Subgroup.normalizer (P : Set G) := by
  apply Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.mp
  rw [rep_mk]
  exact q.property

def atFixed (x : invariantRing P A) (q : FixedCosets P) : invariantRing P A :=
  ⟨translates x q.val, by
    intro g
    rw [← (translates_family x).restrict P g, q.property g]⟩

theorem small_moving (x : invariantRing P A) :
    Small P ((restrict P (transfer P x) - ∑ q : FixedCosets P, atFixed x q).val) := by
  let f (i : G ⧸ P) := if i ∈ fixedPoints P (G ⧸ P) then (0 : A) else translates x i
  refine ⟨G ⧸ P, inferInstance, inferInstance, f, ?_, ?_, ?_⟩
  · intro g i
    by_cases hi : i ∈ fixedPoints P (G ⧸ P)
    · rw [hi g]
      simp only [f, ite_eq_left hi, smul_zero]
    · have hj : g • i ∉ fixedPoints P (G ⧸ P) := by
        intro hj
        have he : i = g • i := by simpa using hj g⁻¹
        exact hi (he.symm ▸ hj)
      simp only [f, ite_eq_right hi, ite_eq_right hj, (translates_family x).restrict P g i]
  · intro i hi
    exact ite_eq_left hi
  · change ∑ i, f i = (∑ i, translates x i) - (∑ q : FixedCosets P, atFixed x q).val
    rw [Fintype.sum_subtype_add_sum_subtype (· ∈ fixedPoints P (G ⧸ P)) f |>.symm,
      Fintype.sum_subtype_add_sum_subtype (· ∈ fixedPoints P (G ⧸ P)) (translates x) |>.symm]
    have hval : (∑ q : FixedCosets P, atFixed x q).val =
        ∑ q : FixedCosets P, translates x q.val :=
      map_sum (invariantRing P A).subtype (atFixed x) univ
    rw [hval]
    have hz (q : FixedCosets P) : f q.val = 0 := ite_eq_left q.property
    have hm (q : {q : G ⧸ P // q ∉ fixedPoints P (G ⧸ P)}) :
        f q.val = translates x q.val := ite_eq_right q.property
    simp only [hz, hm, sum_const_zero, zero_add, add_sub_cancel_left]

theorem brauer_transfer (x : invariantRing P A) :
    br P (restrict P (transfer P x)) = ∑ q : FixedCosets P, br P (atFixed x q) := by
  have h := br_zero.mpr (small_moving x)
  rw [map_sub, map_sum, sub_eq_zero] at h
  exact h

end LieVertices

end
end CommutingLifts
