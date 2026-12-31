module
public import CommutingLifts.LieVerticesFamilies

/-!
# Transfer from a group of order two on arbitrary finite permutation families
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace TwoTrace

open MulAction

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A]
    {P : Subgroup G} {z : G}

structure Pair (P : Subgroup G) (z : G) : Prop where
  sq : z * z = 1
  ne : z ≠ 1
  mem : ∀ g : G, g ∈ P ↔ g = 1 ∨ g = z

theorem Pair.sum (h : Pair P z) {X : Type} [MulAction G X] (f : X → A)
    (hf : Family P f) (h0 : ∀ i ∈ fixedPoints P X, f i = 0)
    (s : Finset X) (hs : ∀ i ∈ s, z • i ∈ s) :
    ∃ y : A, y + z • y = ∑ i ∈ s, f i := by
  have hz : z ∈ P := (h.mem z).mpr (Or.inr rfl)
  have inv (i : X) : z • z • i = i := by rw [← mul_smul, h.sq, one_smul]
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hzero : ∀ i ∈ s, f i = 0
    · exact ⟨0, by rw [smul_zero, zero_add, sum_eq_zero hzero]⟩
    push Not at hzero
    obtain ⟨i, hi, hne⟩ := hzero
    have hn : z • i ≠ i := by
      intro he
      apply hne
      apply h0
      intro g
      rw [Subgroup.smul_def]
      rcases (h.mem g.val).mp g.property with h1|h1
      · rw [h1, one_smul]
      · rw [h1, he]
    have hj : z • i ∈ s.erase i := mem_erase.mpr ⟨hn, hs i hi⟩
    let r := (s.erase i).erase (z • i)
    have hrs : r ⊂ s := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
    have hr (j : X) (hj : j ∈ r) : z • j ∈ r := by
      obtain ⟨h1,h2⟩ := mem_erase.mp hj
      obtain ⟨h3,h4⟩ := mem_erase.mp h2
      refine mem_erase.mpr ⟨fun e => h3 (smul_left_cancel z e),
        mem_erase.mpr ⟨?_,hs _ h4⟩⟩
      intro e
      apply h1
      rw [← e, inv]
    obtain ⟨y,hy⟩ := ih r hrs hr
    refine ⟨y + f i, ?_⟩
    have he : f (z • i) = z • f i := hf ⟨z,hz⟩ i
    rw [smul_add, add_add_add_comm, hy, add_comm (f i), ← he, ← add_assoc,
      sum_erase_add _ _ hj, sum_erase_add _ _ hi]

theorem Pair.small [Fintype G] (h : Pair P z) (x : A) :
    Small P x ↔ ∃ y : A, y + z • y = x := by
  constructor
  · rintro ⟨X, fin, mul, f, hf, h0, rfl⟩
    exact h.sum f hf h0 univ (fun _ _ => mem_univ _)
  rintro ⟨y,rfl⟩
  let f := fun g : G => if g ∈ P then g • y else 0
  refine ⟨G, inferInstance, inferInstance, f, ?_, ?_, ?_⟩
  · intro g i
    simp only [f, Subgroup.smul_def, smul_eq_mul, P.mul_mem_cancel_left g.property]
    split <;> simp [mul_smul]
  · intro i hi
    have he : z * i = i := hi ⟨z, (h.mem z).mpr (Or.inr rfl)⟩
    exact (h.ne (mul_right_cancel (he.trans (one_mul i).symm))).elim
  · have e : univ.filter (fun g : G => g ∈ P) = {1,z} := by ext g; simp [h.mem]
    change ∑ g : G, (if g ∈ P then g • y else 0) = _
    rw [← sum_filter, e, sum_insert (by simp [Ne.symm h.ne]), sum_singleton, one_smul]

end TwoTrace

end LieVertices

end
end CommutingLifts
