module

public import CommutingLifts.LieVerticesClassification

/-!
# Counting a selected subfamily of a complete decomposition

We use actual orthogonal primitive idempotents, so repeated
isomorphic constituents are counted with their multiplicities.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual

namespace Family

variable {A ι : Type} [Ring A] [Fintype ι] {e : A} (d : Decomposition e ι)

theorem sum_idempotent (S : Finset ι) : IsIdempotentElem (∑ i ∈ S, d.p i) :=
  sum_idem S d.p (fun i => (d.prim i).idem) d.orthogonal

theorem sum_inside {S : Finset ι} {i : ι} (h : i ∈ S) :
    Inside (∑ j ∈ S, d.p j) (d.p i) := by
  constructor
  · rw [sum_mul,sum_eq_single_of_mem i h (fun j _ hj => d.orthogonal j i hj),(d.prim i).idem.eq]
  · rw [mul_sum,sum_eq_single_of_mem i h (fun j _ hj => d.orthogonal i j hj.symm),
      (d.prim i).idem.eq]

theorem sum_primitive (S : Finset ι) : Primitive (∑ i ∈ S, d.p i) ↔ S.card = 1 := by
  constructor
  · intro hp
    obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero hp.nonzero
    have he := hp.minimal _ (sum_inside d hi) (d.prim i).idem (d.prim i).nonzero
    refine card_eq_one.mpr ⟨i,eq_singleton_iff_unique_mem.mpr ⟨hi,?_⟩⟩
    intro j hj
    by_contra h
    have he' := (sum_inside d hj).2
    rw [← he,d.orthogonal j i h] at he'
    exact (d.prim j).nonzero he'.symm
  · intro h
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton]
    exact d.prim i

theorem hit [StablePowers A] {S : Finset ι} {z : A}
    (hz : Primitive z) (h : Inside (∑ i ∈ S, d.p i) z) :
    ∃ i ∈ S, Same z (d.p i) := by
  let f (i : ι) := z * d.p i * z
  have hsum : ∑ i ∈ S, f i = z := by
    simp only [f,← sum_mul,← mul_sum,h.2,hz.idem.eq]
  obtain ⟨i,hi,v,hv⟩ := hz.find_factor S f (fun _ => Inside.sandwich hz.idem _) hsum
  obtain ⟨x,y,hxy,hsub,hid,hne,_⟩ :=
    projector_in_factor (d.prim i).idem hz.idem hz.nonzero hv
  exact ⟨i,hi,x,y,hxy,(d.prim i).minimal _ hsub hid hne⟩

end Family

end
end CommutingLifts.LieVertices.Small
