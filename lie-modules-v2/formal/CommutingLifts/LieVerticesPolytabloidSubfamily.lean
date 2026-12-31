module

public import CommutingLifts.LieVerticesPolytabloidRanks

/-!
# Rank and transposition tests for a family of columns
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

variable {K R M X I : Type} [Field K] [Ring R] [Algebra K R]
  [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
  [Fintype X] [Fintype I]
  (c : M ≃ₗ[K] (X → K)) {S : Submodule R M} (v : I → S)

omit [Fintype X] in
theorem columns_contains (u : S) :
    (∃ z : I → K, (columns c v).mulVec z = c u.val) ↔
      u ∈ Submodule.span K (Set.range v) := by
  rw [← Fintype.range_linearCombination, LinearMap.mem_range]
  apply exists_congr
  intro z
  rw [columns_mulVec, c.injective.eq_iff]
  exact Subtype.val_injective.eq_iff

omit [Fintype X] in
theorem columns_rank :
    (columns c v).rank = finrank K (Submodule.span K (Set.range v)) := by
  let d := Fintype.linearCombination K v
  have hk : (columns c v).mulVecLin.ker = d.ker := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, columns_mulVec,
      map_eq_zero_iff c c.injective]
    exact Submodule.coe_eq_zero
  have hr := (columns c v).mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at hr
  rw [← Matrix.finrank_range_mulVecLin, ← Fintype.range_linearCombination]
  exact Nat.add_right_cancel (hr.trans d.finrank_range_add_finrank_ker.symm)

private theorem full_span {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A : Submodule K V) : A = ⊤ ↔ finrank K A = finrank K V :=
  ⟨fun h => by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K] {f : I → Sn n}

omit [Fintype I] in
theorem orbit_mul (g h : Sn n) :
    t.orbit K (g * h) = monomial K g • t.orbit K h := by
  unfold orbit monomial
  rw [map_mul, mul_smul]

theorem full_iff_rank : t.Full K f ↔ (t.B K f).rank = (t.B K id).rank := by
  let _ := t.finite_specht K
  unfold B Full
  rw [columns_rank, columns_rank, show Submodule.span K
    (Set.range (fun i => t.orbit K (id i))) = ⊤ from t.full_all K, finrank_top]
  exact full_span (Submodule.span K (Set.range fun i => t.orbit K (f i)))

theorem full_iff_range : t.Full K f ↔
    ∀ g, ∃ z : I → K, (t.B K f).mulVec z = t.coords K (t.orbit K g).val := by
  unfold Full B
  simp only [columns_contains]
  constructor
  · intro h g
    exact h.symm ▸ Submodule.mem_top
  · intro h
    apply top_unique
    have htop : Submodule.span K (Set.range (t.orbit K)) = ⊤ := t.full_all K
    rw [← htop]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact h g

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
