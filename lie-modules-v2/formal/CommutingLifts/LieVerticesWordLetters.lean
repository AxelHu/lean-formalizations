module
public import CommutingLifts.LieVerticesWordForks

/-!
# Ordered alphabets and their actual permutation words
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [Field K] {n m : ℕ}


def pos (hm : m ≤ n) (i : Fin m) : Letter n :=
  ⟨i.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩

def initial (n m : ℕ) (hm : m ≤ n) : List (Letter n) := List.ofFn (pos hm)

def standard (n : ℕ) := initial n n le_rfl

theorem length_initial (h : m ≤ n) : (initial n m h).length = m := List.length_ofFn

theorem complete (i : Letter n) : i ∈ standard n := by
  have h := Finset.mem_Icc.mp i.property
  apply List.mem_ofFn.mpr
  refine ⟨⟨i.val-1, by omega⟩, Subtype.ext ?_⟩
  change i.val-1+1 = i.val
  omega

theorem distinct (n : ℕ) : (standard n).Nodup := by
  apply List.nodup_ofFn.mpr
  intro x y h
  exact Fin.ext (Nat.add_right_cancel (congrArg Subtype.val h))

theorem list_perm (g : Sn n) : ((standard n).map g).Perm (standard n) := by
  apply (List.perm_ext_iff_of_nodup ((distinct n).map g.injective) (distinct n)).mpr
  intro a
  exact ⟨fun _ => complete a,fun _ =>
    List.mem_map.mpr ⟨g.symm a, complete _,g.apply_symm_apply _⟩⟩

theorem realize {v : List (Letter n)} (hv : v.Perm (standard n)) :
    ∃ g : Sn n, (standard n).map g = v := by
  have hl : v.length = n := hv.length_eq.trans (length_initial _)
  have hi := List.nodup_iff_injective_get.mp (hv.symm.nodup (distinct n))
  let p : Fin n → Letter n := pos le_rfl
  have hb : Function.Bijective p := by
    exact ⟨List.nodup_ofFn.mp (distinct n),fun i => List.mem_ofFn.mp (complete i)⟩
  let e := Equiv.ofBijective p hb
  let f : Fin n → Letter n := fun i => v.get (Fin.cast hl.symm i)
  have hfi : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val v.length) (hi h))
  let g := Equiv.ofBijective (f ∘ e.symm) (Finite.injective_iff_bijective.mp
    (hfi.comp e.symm.injective))
  refine ⟨g,?_⟩
  change (List.ofFn p).map g = v
  rw [List.map_ofFn]
  have he : g ∘ p = f := by
    funext i
    change f (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  rw [he]
  exact List.ext_getElem (by rw [List.length_ofFn,hl])
    (by intro i hi₁ hi₂; rw [List.getElem_ofFn]; rfl)

def endLetter (hm : m + 1 ≤ n) : Letter n := ⟨m+1,Finset.mem_Icc.mpr ⟨by omega,hm⟩⟩

theorem snoc (hm : m + 1 ≤ n) :
    initial n (m+1) hm = initial n m (by omega) ++ [endLetter hm] := by
  rw [initial, List.ofFn_succ', List.concat_eq_append]
  rfl

theorem cycle_front (hm : m+1 ≤ n) :
    (initial n (m+1) hm).map (cycle n (m+1)) =
      endLetter hm :: initial n m (by omega) := by
  rw [initial, List.map_ofFn, List.ofFn_succ]
  have ht (i : Letter n) :
      (cycle n (m+1) i).val = turn (m+1) i.val := by
    rw [← cycle_apply (n := n) (j := m+1) ⟨by omega,hm⟩,
      Equiv.Perm.ofSubtype_apply_of_mem _ i.property]
  congr 1
  · apply Subtype.ext
    change (cycle n (m+1) (pos hm 0)).val = m+1
    rw [ht]
    rfl
  · unfold initial
    congr 1
    funext i
    apply Subtype.ext
    change (cycle n (m+1) (pos hm i.succ)).val = i.val+1
    rw [ht]
    change turn (m+1) (i.val+1+1) = _
    simp [turn, show i.val+1+1 ≤ m+1 by omega]


end Word

end LieVertices

end
end CommutingLifts
