module
public import CommutingLifts.LieVerticesLabelsBound

/-!
# Pairwise distinct simple modules indexed by regular shapes exhaust the simples.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Dynkin
namespace Labels

variable {K : Type} [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p]
local notation "R" => GroupRing K n

variable {D : Type} [AddCommGroup D] [Module K D] [Module (GroupRing K n) D]
    [IsScalarTower K (GroupRing K n) D] [IsSimpleModule (GroupRing K n) D]

variable (Y : Shapes n p → Type)
    [∀ u, AddCommGroup (Y u)] [∀ u, Module K (Y u)]
    [∀ u, Module (GroupRing K n) (Y u)] [∀ u, IsScalarTower K (GroupRing K n) (Y u)]
    [∀ u, IsSimpleModule (GroupRing K n) (Y u)]
    [∀ u, FiniteDimensional K (Y u)]
    (distinct : ∀ u v, Nonempty (Y u ≃ₗ[GroupRing K n] Y v) → u = v)

theorem spans {K E I : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype I]
    [FiniteDimensional K E] (y : I → E) (h : finrank K E ≤ Fintype.card I)
    (test : ∀ i, ∃ t : E →ₗ[K] K, t (y i) = 1 ∧ ∀ j, i ≠ j → t (y j) = 0) :
    LinearIndependent K y ∧ Submodule.span K (Set.range y) = ⊤ := by
  have hi : LinearIndependent K y := by
    apply Fintype.linearIndependent_iff.mpr
    intro g eq i
    obtain ⟨t,ht,ho⟩ := test i
    have he := congrArg t eq
    rw [map_sum,map_zero,sum_eq_single i] at he
    · rw [map_smul,ht,smul_eq_mul,mul_one] at he
      exact he
    · intro j _ hj
      rw [map_smul,ho j hj.symm,smul_zero]
    · exact fun hi => (hi (mem_univ i)).elim
  exact ⟨hi,hi.span_eq_top_of_card_eq_finrank' (le_antisymm hi.fintype_card_le_finrank h)⟩

include distinct in
theorem trace_basis : Submodule.span K (Set.range (fun u => form K p n (Y u))) = ⊤ := by
  let : FiniteDimensional K (forms K p n) :=
    Module.Finite.of_injective (read K p n) read_injective
  have h := spans (K := K) (fun u => form K p n (Y u)) forms_bound (by
    intro i
    obtain ⟨a,hi,ha⟩ := selector (K := K) (n := n) (p := p) (D := Y i)
    exact ⟨point p a,hi,fun j hj => ha (V := Y j) (fun e => hj (distinct i j e))⟩)
  exact h.2

include distinct in
theorem exhaustive : ∃! i, Nonempty (D ≃ₗ[R] Y i) := by
  let : FiniteDimensional K D := simple_dim (n := n)
  have hx : ∃ i, Nonempty (D ≃ₗ[R] Y i) := by
    by_contra! h
    obtain ⟨a,hd,ha⟩ := selector (K := K) (n := n) (p := p) (D := D)
    have hc : Submodule.span K (Set.range (fun u => form K p n (Y u))) ≤ (point p a).ker := by
      apply Submodule.span_le.mpr
      rintro x ⟨u,rfl⟩
      exact ha (V := Y u) (fun ⟨e⟩ => (h u).false e)
    rw [trace_basis Y distinct] at hc
    have hz := LinearMap.mem_ker.mp (hc (Submodule.mem_top (x := form K p n D)))
    exact one_ne_zero (hd.symm.trans hz)
  obtain ⟨i,⟨e⟩⟩ := hx
  refine ⟨i,⟨e⟩,?_⟩
  rintro j ⟨f⟩
  exact distinct _ _ ⟨f.symm.trans e⟩

end Labels

end LieVertices

end
end CommutingLifts
