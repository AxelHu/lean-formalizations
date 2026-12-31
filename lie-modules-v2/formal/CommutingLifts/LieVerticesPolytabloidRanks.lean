module

public import CommutingLifts.LieVerticesPolytabloidRadical
public import CommutingLifts.LieVerticesPolytabloidGram
public import CommutingLifts.LieVerticesSmallWever

/-!
# The two exact ranks and the Dynkin square identity on tabloids
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Matrix
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]
variable {I : Type}

/-- Each column is the signed sum of row tabloids of one filling. -/
def B (f : I → Sn n) : Matrix t.Tabloid I K :=
  columns (t.coords K) (fun i => t.orbit K (f i))

theorem B_apply (f : I → Sn n) (a : t.Tabloid) (i : I) :
    t.B K f a i = ∑ c : t.colGroup,
      if a = t.tab (f i * c.val) then eps K c.val else 0 :=
  t.orbit_entry K (f i) a

/-- The actual Dynkin product acting on the ambient permutation module. -/
def W : Matrix t.Tabloid t.Tabloid K :=
  actionMatrix (t.coords K) (GroupRing K n) (omegaElement K n)

theorem W_mulVec (u : t.Space K) :
    (t.W K).mulVec (t.coords K u) = t.coords K (omegaElement K n • u) :=
  action_mulVec (t.coords K) _ u

theorem W_square (hn : 1 ≤ n) :
    (t.W K) ^ 2 = (n : K) • t.W K := by
  unfold W
  rw [pow_two, ← map_mul, Small.dynkin_square K hn, map_smul]

theorem W_square_columns (hn : 1 ≤ n) (f : I → Sn n) :
    (t.W K) ^ 2 * t.B K f = (n : K) • (t.W K * t.B K f) := by
  rw [t.W_square K hn, Matrix.smul_mul]

theorem finite_specht : Module.Finite K (t.specht K) := by
  apply Module.Finite.of_surjective (Fintype.linearCombination K (t.orbit K))
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  exact t.full_all K

private theorem finite_subquotient {R M : Type} [Ring R] [Algebra K R]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
    (S : Submodule R M) (L : Submodule R S) [Module.Finite K S] :
    Module.Finite K (subquotient S L) :=
  Module.Finite.of_surjective (L.mkQ.restrictScalars K) L.mkQ_surjective

theorem finite_quotient : Module.Finite K (t.SimpleQuot K) := by
  let _ := t.finite_specht K
  exact finite_subquotient K (t.specht K) (t.radical K)

variable [Fintype I] {f : I → Sn n}

/-- The Gram rank measures the dimension even when the quotient is zero. -/
theorem dimension (hf : t.Full K f) :
    ((t.B K f)ᵀ * t.B K f).rank = finrank K (t.SimpleQuot K) :=
  gram_rank (t.coords K) (fun i => t.orbit K (f i)) hf (t.radical K) t.mem_radical

theorem dynkin_rank (hf : t.Full K f) :
    ((t.B K f)ᵀ * t.W K * t.B K f).rank =
      finrank K (Algebra.lsmul K K (t.SimpleQuot K) (omegaElement K n)).range :=
  paired_rank (t.coords K) (fun i => t.orbit K (f i)) hf (t.radical K)
    t.mem_radical (omegaElement K n)

theorem simple_of_gram (hf : t.Full K f) (h : 0 < ((t.B K f)ᵀ * t.B K f).rank) :
    IsSimpleModule (GroupRing K n) (t.SimpleQuot K) := by
  let _ := t.finite_quotient K
  rw [t.dimension K hf] at h
  exact t.simple_quotient (finrank_pos_iff.mp h)

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
