module
public import TriplePrice.FlagPeeling

/-!
# Simultaneous splitting over the ground field

This uses the two actual subspace chains, with neither a basis nor
compatibility of their orders as an input. Empty spaces are allowed.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]

theorem adapted_set {S T : Set (Submodule K W)} (hS : Nested S) (hT : Nested T)
    (H : Submodule K W) :
    ∃ E : Set W, LinearIndepOn K id E ∧ (∀ x ∈ E, x ∈ H) ∧
      ∀ A ∈ insert ⊤ (S ∪ T), ∀ y ∈ H, y ∈ A → y ∈ span K (E ∩ (A : Set W)) := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    by_cases hz : H = ⊥
    · subst H
      refine ⟨∅, by simp, by simp, ?_⟩
      intro A _ y hy _
      rw [mem_bot] at hy
      simp [hy]
    obtain ⟨x, hx, J, hj, nx, hp⟩ := peel hS hT hz
    obtain ⟨E, he, hl, hs⟩ := ih J hj
    have heJ : span K E ≤ J := span_le.mpr fun _ hy => hl _ hy
    have hxE : x ∉ E := fun h => nx (hl x h)
    refine ⟨insert x E, (linearIndepOn_id_insert hxE).mpr ⟨he, fun h => nx (heJ h)⟩, ?_, ?_⟩
    · intro y hy
      rcases hy with rfl | h
      · exact hx
      · exact hj.le (hl y h)
    intro A ha y hy hya
    obtain ⟨a, hjy, hax⟩ := hp y hy
    let P := span K (insert x E ∩ (A : Set W))
    have hmem : a • x ∈ A ∧ a • x ∈ P := by
      rcases hax A ha hya with rfl | h
      · simp
      exact ⟨A.smul_mem a h, P.smul_mem a (subset_span ⟨Set.mem_insert _ _, h⟩)⟩
    have hsub : span K (E ∩ (A : Set W)) ≤ P :=
      span_mono (fun _ h => ⟨Set.mem_insert_of_mem _ h.1, h.2⟩)
    have hz' := hsub (hs A ha _ hjy (A.sub_mem hya hmem.1))
    simpa only [sub_add_cancel] using P.add_mem hz' hmem.2

/-- For either flag, membership is tested on all nonzero coordinates. -/
def Adapted {J : Type*} (B : Basis J K W) (A : Submodule K W) : Prop :=
  ∀ y, y ∈ A ↔ ∀ j, B.repr y j ≠ 0 → B j ∈ A

omit [FiniteDimensional K W] in
theorem adapted_of_span {J : Type*} (B : Basis J K W) (A : Submodule K W)
    (h : ∀ y ∈ A, y ∈ span K (Set.range B ∩ (A : Set W))) : Adapted B A := by
  let s := {j | B j ∈ A}
  have he : B '' s = Set.range B ∩ (A : Set W) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨j, rfl⟩, h⟩
      exact ⟨j, h, rfl⟩
  intro y
  constructor
  · intro hy j hj
    have hu := h y hy
    rw [← he, B.mem_span_image] at hu
    exact hu (Finsupp.mem_support_iff.mpr hj)
  · intro hy
    have hm : y ∈ span K (B '' s) :=
      B.mem_span_image.mpr fun j hj => hy j (Finsupp.mem_support_iff.mp hj)
    rw [he] at hm
    exact (span_le.mpr fun _ hx => hx.2 : span K (Set.range B ∩ (A : Set W)) ≤ A) hm

theorem common_basis {S T : Set (Submodule K W)} (hS : Nested S) (hT : Nested T) :
    ∃ B : Basis (Fin (finrank K W)) K W, ∀ A ∈ S ∪ T, Adapted B A := by
  obtain ⟨E, he, _, hs⟩ := adapted_set hS hT ⊤
  have ht : ⊤ ≤ span K E := by
    intro y hy
    exact span_mono (Set.inter_subset_left) (hs ⊤ (Set.mem_insert _ _) y hy hy)
  have hr : Set.range (fun x : E => id (x : W)) = E := by simp
  let B := Basis.mk he.linearIndependent (by rw [hr]; exact ht)
  let p := B.indexEquiv (Module.finBasis K W)
  refine ⟨B.reindex p, ?_⟩
  intro A ha
  apply adapted_of_span
  have hr' : Set.range (B.reindex p) = E := by
    simp only [Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact (congrArg Set.range (show ⇑B = fun x : E => id (x : W) from
      funext (fun _ => Basis.mk_apply _ _ _))).trans hr
  rw [hr']
  exact fun y hy => hs A (Set.mem_insert_of_mem _ ha) y mem_top hy

end TriplePrice.Flags
