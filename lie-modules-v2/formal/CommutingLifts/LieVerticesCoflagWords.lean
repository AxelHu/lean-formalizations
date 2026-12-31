module
public import CommutingLifts.LieVerticesCommutator
public import CommutingLifts.LieVerticesWordActual

/-!
# The canonical determinant map sends the standard flag to the actual Dynkin element
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}

namespace Path

open Equiv Word Dynkin

variable (K : Type) [Field K] {n : ℕ} [Nonempty (Letter n)]

def encode : Coh (Letter n) K →ₗ[K] W K (Letter n) where
  toFun v := ∑ g : Sn n, evaluate K (prev ((Word.standard n).map g)) v •
    letterWord K ((Word.standard n).map g)
  map_add' v w := by simp [add_smul,sum_add_distrib]
  map_smul' t v := by simp [smul_sum,mul_smul]

theorem encode_apply (v : Coh (Letter n) K) :
    encode K v = ∑ g : Sn n, evaluate K (prev ((Word.standard n).map g)) v •
      letterWord K ((Word.standard n).map g) := rfl

theorem encode_action (g : Sn n) (v : Coh (Letter n) K) :
    encode K (Rho (Letter n) K g v) = twist K g • Word.subst g (encode K v) := by
  rw [encode_apply,encode_apply,map_sum,smul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  have he : (Word.standard n).map (Equiv.mulLeft g h) =
      ((Word.standard n).map h).map g := by rw [List.map_map]; rfl
  rw [he,equivariant K g _ _ (prev_map g _) v,map_smul,subst_word,mul_smul]

omit [Nonempty (Letter n)] in
theorem ordered (n : ℕ) : (Word.standard n).Pairwise (· < ·) := by
  apply List.pairwise_ofFn.mpr
  intro i j h
  change i.val + 1 < j.val + 1
  exact Nat.add_lt_add_right h _

theorem canonical_word :
    encode K (standard (Letter n) K) = comb K (Word.standard n) := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro v
  let w := v.toList
  change atWord w (encode K (standard (Letter n) K)) = atWord w (comb K (Word.standard n))
  rw [encode_apply,map_sum]
  by_cases hv : w.Perm (Word.standard n)
  · obtain ⟨g,hg⟩ := Word.realize hv
    rw [sum_eq_single g]
    · let a : Letter n := univ.min' univ_nonempty
      have hm : ∀ b, a ≤ b := fun b => min'_le _ b (mem_univ _)
      have hn : Word.standard n ≠ [] := List.ne_nil_of_mem (Word.complete a)
      rw [hg,map_smul,at_word,ite_eq_left rfl,smul_eq_mul,mul_one,
        complete K w (fun i => hv.mem_iff.mpr (Word.complete _))]
      exact (at_score K _ _ hn (ordered _) ⟨a,Word.complete a,hm⟩ hv).symm
    · intro h _ hh
      have he : (Word.standard n).map h ≠ w := by
        intro ht
        exact hh (Equiv.ext fun i => List.map_inj_left.mp (ht.trans hg.symm) i (Word.complete i))
      simp [he]
    · simp
  · have he (g : Sn n) : (Word.standard n).map g ≠ w :=
      fun h => hv (h ▸ list_perm g)
    have hz : atWord w (comb K (Word.standard n)) = 0 :=
      by_contra fun h => hv (perm_of_at (comb_mem _) h)
    simp [hz,he]

theorem contains (hn : 1 ≤ n) :
    LinearMap.range (readLie K n) ≤ LinearMap.range (encode (n := n) K) := by
  rintro _ ⟨u,rfl⟩
  apply read_induction hn _ u
  intro v hv
  obtain ⟨g,rfl⟩ := Word.realize hv
  refine ⟨twist K g • Rho (Letter n) K g (standard (Letter n) K),?_⟩
  rw [map_smul,encode_action,canonical_word,subst_comb,smul_smul,twist_sq,one_smul]

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
