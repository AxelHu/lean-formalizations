module

public import CommutingLifts.LieVerticesSmallThinRows

/-!
# All nonprojective occurrences lie in a single row

Choose any nonprojective occurrence, and then a vertex for it.
Conjugation and the dimension bound force every other nonprojective
occurrence into that same row. This also proves existence in the
top row under the indicated small-degree hypotheses.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual Module Selected

namespace Bounds

variable {K ι : Type} [Field K] [Fintype ι] {n p d m : ℕ}
    [Fact p.Prime] [CharP K p] (D : Parts K (Sn n) (lie K n) ι)

theorem exists_nonproject (p : ℕ) [Fact p.Prime] [CharP K p] (hn : 1 ≤ n) (hp : p ∣ n) :
    Nonempty (Nonprojects D) := by
  by_contra h
  have ht := trace_sum univ D.p (P := ⊥) (fun i _ =>
    (occurrence_trace D i).mpr (by_contra fun hc => h ⟨i,hc⟩))
  rw [D.total] at ht
  exact (projective_iff K p hn).mp (higman.mpr ht) hp

variable (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d*m) (ht : p^(d-1)*m ≤ 4)

include hm hpm hn ht

theorem top_of_nonproject (i : Nonprojects D) :
    ∃ P : Subgroup (Sn n), IsPGroup p P ∧ Supported P (Letter n) p ∧ Nat.card P = p^d ∧
      Nat.card (Index P (Letter n)) = m ∧ Vertex K P (D.summand i.val) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  obtain ⟨P,hv⟩ := exists_vertex (D.prim i.val)
  have hne : P ≠ ⊥ := by
    intro hz
    subst P
    exact i.property ((occurrence_trace D i.val).mp hv.1)
  have hg := vertex_p_group p (D.prim i.val).idem hv
  have hv' := (D.vertex_iff _ i.val).mpr hv
  obtain ⟨hs,ha,horb⟩ := forced_order D hm hpm hn ht hg hne ⟨i.val,hv'⟩
  exact ⟨P,hg,hs,ha,horb,hv'⟩

theorem small_indecomposable (hd : 1 ≤ d) (hl : m ≤ 2) :
    Indecomposable (GroupRing K n) (projectiveFreePart D) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  have hp : p.Prime := Fact.out
  have hpos : 1 ≤ n := hn.symm ▸ Nat.mul_pos (pow_pos hp.pos _) hm
  have hdv : p ∣ n := hn.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega : d ≠ 0)) _
  obtain ⟨i⟩ := exists_nonproject D p hpos hdv
  obtain ⟨P,hg,hs,ha,horb,hi⟩ := top_of_nonproject D hm hpm hn ht i
  have hu := thin_unique D hg hpos hs horb hl
  rw [projectiveFreePart_iff,Fintype.card_eq_one_iff]
  refine ⟨i,?_⟩
  intro j
  obtain ⟨Q,_,hs',ha',_,hj⟩ := top_of_nonproject D hm hpm hn ht j
  obtain ⟨g,hg'⟩ := FreeAction.conjugate hs hs' (ha.trans ha'.symm)
  have hv := (D.vertex_iff P j.val).mpr
    (vertex_conjugate g hg' (D.prim j.val) ((D.vertex_iff Q j.val).mp hj))
  exact Subtype.ext (congrArg (fun x : D.Occurs P => x.val) (hu.elim ⟨j.val,hv⟩ ⟨i.val,hi⟩))

end Bounds

end
end CommutingLifts.LieVertices.Small
