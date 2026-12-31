module
public import CommutingLifts.LieVerticesLines
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# One-step inversion of the translation-source marks on the subgroup lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Marks

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {V Q : Subgroup G} {p : ℕ} [Fact p.Prime]

def affineSize (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => (p^(j+1)-1) * affineSize p j

theorem size_prod (p c : ℕ) : affineSize p c = ∏ i ∈ range c, (p^(i+1) - 1) := by
  induction c with
  | zero => simp [affineSize]
  | succ c ih => rw [affineSize, ih, prod_range_succ, mul_comm]

def nodes (p : ℕ) (G X : Type) [Group G] [Fintype G] [MulAction G X] :
    Finset (Subgroup G) :=
  let _ := Fintype.ofFinite (Subgroup G)
  univ.filter (FreeElementary p X)

omit [Fact p.Prime] in
@[simp] theorem mem_nodes : Q ∈ nodes p G X ↔ FreeElementary p X Q := by
  simp [nodes]

def overgroups (p : ℕ) (X : Type) [MulAction G X] (V : Subgroup G) : Finset (Subgroup G) :=
  (nodes p G X).filter (oneStep p V)

def coefficient (p : ℕ) (V Q : Subgroup G) : ℕ :=
  if V ≤ Q then affineSize p (rk p Q - rk p V) else 0

theorem cancel (h : FreeElementary p X Q) (V : Subgroup G) :
    coefficient p V Q = (if V = Q then 1 else 0) +
      (∑ U ∈ overgroups p X V, coefficient p U Q) * (p-1) := by
  have he (U : Subgroup G) (hu : U ∈ overgroups p X V) :
      coefficient p U Q =
        if U ≤ Q then affineSize p (rk p Q - (rk p V + 1)) else 0 := by
    obtain ⟨ha, hb⟩ := mem_filter.mp hu
    rw [coefficient, (mem_nodes.mp ha).next_rank hb]
  rw [sum_congr (s₂ := overgroups p X V) rfl he, ← sum_filter, sum_const, smul_eq_mul,
    mul_right_comm]
  by_cases hv : V ≤ Q
  · have hc := h.one_step_count hv ((overgroups p X V).filter (· ≤ Q)) (by
      intro U
      simp only [overgroups, mem_filter, mem_nodes, and_assoc]
      exact ⟨fun h => h.2, fun z => ⟨h.down z.2, z⟩⟩)
    rw [coefficient, ite_eq_left hv, hc]
    rcases hv.eq_or_lt with rfl | hlt
    · simp [affineSize]
    · have hr := h.rank_lt hlt
      rw [ite_eq_right hlt.ne, zero_add]
      generalize h1 : rk p Q - rk p V = j
      cases j with
      | zero => omega
      | succ j =>
        rw [affineSize, show rk p Q - (rk p V + 1) = j by omega]
  · have hc : ((overgroups p X V).filter (· ≤ Q)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro U hu
      obtain ⟨hu', huq⟩ := mem_filter.mp hu
      exact hv ((mem_filter.mp hu').2.1.trans huq)
    rw [coefficient, ite_eq_right hv, ite_eq_right (fun h => hv h.le), hc]
    simp

def weighted (p : ℕ) (X : Type) [MulAction G X] (w : Subgroup G → ℕ) (V : Subgroup G) : ℕ :=
  ∑ Q ∈ nodes p G X, coefficient p V Q * w Q

/-- Exact inversion, stated additively so that no truncated subtraction is used. -/
theorem step_inverse (hv : FreeElementary p X V) (w : Subgroup G → ℕ) :
    weighted p X w V = w V + (p-1) * ∑ U ∈ overgroups p X V, weighted p X w U := by
  unfold weighted
  rw [sum_comm (s := overgroups p X V), mul_sum]
  have ht : w V = ∑ Q ∈ nodes p G X, if V = Q then w Q else 0 := by
    rw [sum_ite_eq_of_mem _ _ w (mem_nodes.mpr hv)]
  conv_rhs => lhs; rw [ht]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro Q hQ
  rw [cancel (mem_nodes.mp hQ), ← sum_mul]
  split <;> ring

theorem uniform_step (hv : FreeElementary p X V)
    (w : Subgroup G → ℕ) (y : ℕ → ℕ)
    (hy : ∀ Q, FreeElementary p X Q → weighted p X w Q = y (rk p Q)) :
    y (rk p V) = w V + (p-1) * (overgroups p X V).card * y (rk p V + 1) := by
  have he (U : Subgroup G) (hu : U ∈ overgroups p X V) :
      weighted p X w U = y (rk p V + 1) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hu
    rw [hy U (mem_nodes.mp ha), (mem_nodes.mp ha).next_rank hb]
  rw [← hy V hv, step_inverse hv, sum_congr (s₂ := overgroups p X V) rfl he,
    sum_const, smul_eq_mul, mul_assoc]

end Marks

end LieVertices

end
end CommutingLifts
