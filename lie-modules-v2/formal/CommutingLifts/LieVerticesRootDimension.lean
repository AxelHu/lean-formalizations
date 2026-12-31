module
public import CommutingLifts.LieVerticesCoflagWords

/-!
# The rooted minor and exact image of partition cohomology in ordinary words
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

theorem dimension [LinearOrder X] [Fintype X] (a : X) :
    finrank K (Coh X K) = (Fintype.card X - 1).factorial := by
  obtain ⟨r,hr,he,_⟩ := rooted_basis a
  exact (r.coordinates K hr).finrank_eq.trans ((finrank_pi _).trans he)

omit [Nonempty (Letter n)] in
theorem lower (hn : 1 ≤ n) :
    (Fintype.card (Letter n) - 1).factorial ≤
      finrank K (LinearMap.range (readLie K n)) := by
  have nz : Word.standard n ≠ [] :=
    List.ne_nil_of_mem (Word.complete (⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩ : Letter n))
  obtain ⟨a,l,he⟩ := List.exists_cons_of_ne_nil nz
  let tailWord (g : Perm (Tail a)) := l.map (Perm.ofSubtype g)
  have eq (g : Perm (Tail a)) :
      (Word.standard n).map (Perm.ofSubtype g) = a :: tailWord g := by
    rw [he,List.map_cons,Perm.ofSubtype_apply_of_not_mem g (not_not.mpr rfl)]
  have hp (g : Perm (Tail a)) : (a :: tailWord g).Perm (Word.standard n) :=
    (eq g) ▸ list_perm (Perm.ofSubtype g)
  have hi : Function.Injective tailWord := by
    intro g h e
    apply Perm.ofSubtype_injective
    apply Equiv.ext
    have he' := (eq g).trans ((congrArg (List.cons a) e).trans (eq h).symm)
    exact fun i => List.map_inj_left.mp he' i (Word.complete i)
  let y (g : Perm (Tail a)) : LinearMap.range (readLie K n) :=
    ⟨comb K (a :: tailWord g), has_comb hn _ (hp g)⟩
  have ev (g h : Perm (Tail a)) :
      atWord (a :: tailWord h) (y g).val = if g = h then 1 else 0 := by
    have hg := (List.nodup_cons.mp ((hp g).nodup_iff.mpr (distinct n))).1
    simpa only [hi.eq_iff] using (comb_first (K := K) a (tailWord g) (tailWord h) hg)
  have indep : LinearIndependent K y := by
    apply linearIndependent_iff'.mpr
    intro s f hf i hi
    apply_fun fun v : LinearMap.range (readLie K n) => atWord (a :: tailWord i) v.val at hf
    simpa [Submodule.coe_sum,map_sum,ev,smul_eq_mul,hi] using hf
  rw [← tail_size a]
  have hl := indep.fintype_card_le_finrank
  rw [Fintype.card_perm] at hl
  convert hl using 2
  congr 2
  exact Subsingleton.elim ..

theorem images (hn : 1 ≤ n) :
    LinearMap.range (encode (n := n) K) = LinearMap.range (readLie K n) := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le (contains K hn)
  apply (LinearMap.finrank_range_le _).trans
  rw [dimension K (Classical.arbitrary (Letter n))]
  exact lower K hn

theorem injective (hn : 1 ≤ n) : Function.Injective (encode (n := n) K) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have hh := (encode (n := n) K).finrank_range_add_finrank_ker
  rw [images K hn,dimension K (Classical.arbitrary (Letter n))] at hh
  have := lower K hn
  omega

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
