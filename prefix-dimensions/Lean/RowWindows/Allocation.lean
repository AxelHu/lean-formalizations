module
public import RowWindows.Rounding

/-!
# Constructing the reverse maps

A vertex of the regular target with an auxiliary index chooses a distinct
vertex of the source. The auxiliary index may shrink or grow with depth.
Observation columns are projections or zero, and the decoder selects
one source leaf for each target leaf.
-/

@[expose] public section
namespace RowWindows.Compare
open scoped Classical
open Function

variable {S T : Levels} {C : ℕ} {K : Type*} [Field K]

abbrev lanes (S T : Levels) (C i : ℕ) := width S.arity T.arity C i

noncomputable def split (S T : Levels) (C i : ℕ) :
    (Fin (T.arity i) × Fin (lanes S T C (i+1))) ↪
      (Fin (lanes S T C i) × Fin (S.arity i)) := by
  apply Classical.choice
  apply Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod,Fintype.card_fin,lanes]
  rw [width,Nat.mul_comm (T.arity i)]
  exact Nat.div_mul_le_self _ _

abbrev Paths (S T : Levels) (C i : ℕ) :=
    (T.vertex i × Fin (lanes S T C i)) ↪ S.vertex i

noncomputable def extendOne {i : ℕ} (p : Paths S T C i) : Paths S T C (i+1) :=
  let w := lanes S T C (i+1)
  let e := Equiv.prodCongr (T.child i).symm (Equiv.refl (Fin w))
  let f := Equiv.prodAssoc (T.vertex i) (Fin (T.arity i)) (Fin w)
  let g := (Embedding.refl _).prodMap (split S T C i)
  let j := (Equiv.prodAssoc (T.vertex i) (Fin (lanes S T C i)) (Fin (S.arity i))).symm
  let k := p.prodMap (Embedding.refl _)
  e.toEmbedding.trans (f.toEmbedding.trans
    (g.trans (j.toEmbedding.trans (k.trans (S.child i).toEmbedding))))

theorem extendOne_parent {i : ℕ} (p : Paths S T C i) (v : T.vertex (i+1))
    (r : Fin (lanes S T C (i+1))) :
    ∃ u, S.parent i (extendOne p (v,r)) = p (T.parent i v,u) := by
  let z := split S T C i (((T.child i).symm v).2,r)
  refine ⟨z.1,?_⟩
  change ((S.child i).symm ((S.child i) (p (T.parent i v,z.1),z.2))).1 = _
  rw [Equiv.symm_apply_apply]

noncomputable def allocation (p : Paths S T C 0) : ∀ i, Paths S T C i
  | 0 => p
  | i+1 => extendOne (allocation p i)

noncomputable def read (K : Type*) [Field K] (p : Paths S T C 0) :
    Observations S T K := fun i => Function.extend
      (allocation p (i+1)) (fun z => LinearMap.proj z.1) (fun _ => 0)

theorem read_active (p : Paths S T C 0) (x : T.Covectors K) (i : ℕ)
    (v : T.vertex i) (r : Fin (lanes S T C i)) :
    S.evaluate (pull (read K p) x) i (allocation p i (v,r)) =
      T.evaluate x i v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨u,hu⟩ := extendOne_parent (allocation p i) v r
    change S.parent i (allocation p (i+1) (v,r)) = _ at hu
    have hr : read K p i (allocation p (i+1) (v,r)) (x i) = x i v := by
      unfold read
      rw [(allocation p (i+1)).injective.extend_apply]
      rfl
    change S.evaluate (pull (read K p) x) i (S.parent i (allocation p (i+1) (v,r))) *
      read K p i (allocation p (i+1) (v,r)) (x i) = T.evaluate x i (T.parent i v) * x i v
    rw [hu,ih,hr]

theorem sufficient (K : Type*) [Field K] (n : ℕ)
    (hC : Fintype.card (T.vertex 0) * C ≤ Fintype.card (S.vertex 0))
    (hw : 0 < width S.arity T.arity C n) :
    ∃ (F : Observations S T K) (D : T.vertex n → S.vertex n → K), Converts n F D := by
  have h : Nonempty (Paths S T C 0) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin]
    exact hC
  obtain ⟨p⟩ := h
  let u := fun v : T.vertex n => allocation p n (v,⟨0,hw⟩)
  refine ⟨read K p,fun v w => if w = u v then 1 else 0,?_⟩
  intro x v
  simpa [ite_mul,u] using (read_active p x n v ⟨0,hw⟩).symm

theorem full_prefix_iff (K : Type*) [Field K] (n : ℕ)
    (hT : 0 < Fintype.card (T.vertex 0))
    (hC : Fintype.card (S.vertex 0) = C * Fintype.card (T.vertex 0)) :
    (∃ (F : Observations S T K) (D : T.vertex n → S.vertex n → K), Converts n F D)
      ↔ 0 < width S.arity T.arity C n := by
  constructor
  · rintro ⟨F,D,h⟩
    exact h.necessary hT hC.le
  · exact sufficient K n (by rw [hC,Nat.mul_comm C])

end RowWindows.Compare
