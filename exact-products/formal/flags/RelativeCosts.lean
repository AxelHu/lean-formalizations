import FirstCut

/-!
Freeze a closed observation C, and work on the remaining roots.
This constructs the relative family from the original one. No extra
assumption that the residual information is positive is needed.
-/

noncomputable section
namespace FlagRecovery.Price.Family
open Finset
variable {ι : Type*} [DecidableEq ι] (F : Family ι) {C : Finset ι}

theorem absorb {C J : Finset ι} (sub : C ⊆ J) : C ∪ (J \ C) = J := by
  ext i
  by_cases h : i ∈ C
  · simp [h, sub h]
  simp [h]

omit [DecidableEq ι] in
theorem avoid {D C : Finset ι} (h : Disjoint D C) {i : ι} (hi : i ∈ D) :
    i ∉ C := fun m => disjoint_left.mp h hi m

theorem erase_base {D A : Finset ι} (dis : Disjoint D C) :
    (C ∪ D) \ (C ∪ A) = D \ A := by
  ext i
  simp only [mem_sdiff, mem_union]
  have imp : i ∈ D → i ∉ C := avoid dis
  tauto

def relative (cl : F.closed C) : Family ι where
  roots := F.roots \ C
  w := F.w
  info D := F.info (C ∪ D) - F.info C
  admissible D := Disjoint D C ∧ F.admissible (C ∪ D)
  closed D := Disjoint D C ∧ F.closed (C ∪ D)
  ordinary D := Disjoint D C ∧ F.ordinary (C ∪ D)
  top := by
    refine ⟨sdiff_disjoint, ?_⟩
    rw [absorb (F.within (F.closed_adm cl))]
    exact F.top
  within := by
    intro D d i hi
    exact mem_sdiff.mpr ⟨F.within d.2 (mem_union_right _ hi), avoid d.1 hi⟩
  positive := fun i hi => F.positive i (mem_sdiff.mp hi).1
  union := by
    intro A D a d
    refine ⟨disjoint_union_left.mpr ⟨a.1,d.1⟩, ?_⟩
    have same : C ∪ A ∪ (C ∪ D) = C ∪ (A ∪ D) := by
      ext i
      simp only [mem_union]
      tauto
    rw [← same]
    exact F.union a.2 d.2
  closed_adm := fun cl => ⟨cl.1, F.closed_adm cl.2⟩
  mono := by
    intro A D a d sub
    exact sub_le_sub_right (F.mono a.2 d.2 (union_subset_union (Subset.refl _) sub)) _
  cap := by
    intro D d
    have step := F.increment (F.closed_adm cl) d.2 subset_union_left
    have e : (C ∪ D) \ C = D := by
      simpa using (erase_base (A := ∅) d.1)
    rw [e] at step
    linarith only [step]
  increment := by
    intro A D a d sub
    have step := F.increment a.2 d.2 (union_subset_union (Subset.refl _) sub)
    rw [erase_base d.1] at step
    linarith only [step]
  extend := by
    intro D d
    obtain ⟨J, jc, sub, eq⟩ := F.extend d.2
    have e := absorb (subset_union_left.trans sub)
    refine ⟨J \ C, ⟨sdiff_disjoint, by rwa [e]⟩, ?_, by rw [e, eq]⟩
    intro i hi
    exact mem_sdiff.mpr ⟨sub (mem_union_right _ hi), avoid d.1 hi⟩
  known := by
    intro J A D j d sub a eq
    have h : F.info (C ∪ D ∪ (C ∪ A)) = F.info (C ∪ D) := by
      have e : C ∪ D ∪ (C ∪ A) = C ∪ (D ∪ A) := by
        ext i
        simp only [mem_union]
        tauto
      rw [e]
      linarith only [eq]
    have k := F.known j.2 d.2 (union_subset_union (Subset.refl _) sub) a.2 h
    intro i hi
    exact (mem_union.mp (k (mem_union_right _ hi))).resolve_left (avoid a.1 hi)
  nonzero := by
    intro P p _ ne
    have pc := F.closed_adm p.2
    apply sub_pos.mpr
    apply lt_of_le_of_ne (F.mono (F.closed_adm cl) pc subset_union_left)
    intro eq
    have k := F.known cl (F.closed_adm cl) (Subset.refl C) pc
      (by rw [← union_assoc, union_idempotent, eq])
    obtain ⟨i, hi⟩ := ne
    exact avoid p.1 hi (k (mem_union_right _ hi))

theorem relative_remove (cl : F.closed C) (out : F.Outside C) :
    (F.relative cl).Removable := by
  intro J jc no
  change Disjoint J C ∧ F.closed (C ∪ J) at jc
  obtain ⟨i, hi, away, ad, gain⟩ := out _ jc.2 subset_union_left
    (fun ordinary => no ⟨jc.1,ordinary⟩)
  have hij : i ∈ J := (mem_union.mp hi).resolve_left away
  have e : C ∪ J.erase i = (C ∪ J).erase i := by
    ext k
    by_cases h : k = i
    · simp [h, away]
    simp [h]
  refine ⟨i, hij, ⟨Disjoint.mono_left (erase_subset _ _) jc.1, by
    rwa [e]⟩, ?_⟩
  change F.info (C ∪ J) - F.info C =
    F.info (C ∪ J.erase i) - F.info C + F.w i
  rw [e]
  linarith only [gain]

theorem relative_cost (cl : F.closed C) (out : F.Outside C)
    {g : Finset ι → ι → Block}
    (pairs : (F.relative cl).HasPair g) (directions : (F.relative cl).Directions g)
    {D : Finset ι} (ad : F.admissible D) (dis : Disjoint D C) :
    F.info (C ∪ D) = F.info C + min (F.info F.roots - F.info C) (cost F.w D) := by
  have ac := F.closed_adm cl
  have nn : ∀ A, (F.relative cl).admissible A → 0 ≤ (F.relative cl).info A :=
    fun _ a => sub_nonneg.mpr (F.mono ac a.2 subset_union_left)
  have eq := (F.relative cl).all_costs (F.relative_remove cl out) nn pairs directions
    (D := D) ⟨dis,F.union ac ad⟩
  change F.info (C ∪ D) - F.info C =
    min (F.info (C ∪ (F.roots \ C)) - F.info C) (cost F.w D) at eq
  rw [absorb (F.within ac)] at eq
  linarith only [eq]

end FlagRecovery.Price.Family
