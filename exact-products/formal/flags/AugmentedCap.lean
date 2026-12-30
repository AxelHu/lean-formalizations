import AllCosts

/-!
The affine configuration problem has two upper bounds apart from the
total information. Each is monotone and can increase by no more than
the cost of the added positions.
-/

noncomputable section
namespace FlagRecovery.Price.Family
open Finset
variable {ι : Type*} [DecidableEq ι] (F : Family ι) (L : Finset ι)

def limited (D : Finset ι) :=
  min (cost F.w D) (F.info L + cost F.w (D \ L))

def Short (D : Finset ι) :=
  F.info D < min (F.info F.roots) (F.limited L D)

def Bad (P : Finset ι) := F.closed P ∧ F.ordinary P ∧ F.Short L P

theorem cap_form (D : Finset ι) :
    F.limited L D = cost F.w (D \ L) + min (F.info L) (cost F.w (D ∩ L)) := by
  have eq : cost F.w (D \ L) + cost F.w (D ∩ L) = cost F.w D := by
    rw [cost,cost,cost,← sum_union]
    · congr 1; ext i; simp; tauto
    exact disjoint_left.mpr fun i hi h => (mem_sdiff.mp hi).2 (mem_inter.mp h).2
  unfold limited
  rw [← min_add_add_left,eq,add_comm _ (F.info L),min_comm]

theorem upper_cap (al : F.admissible L) {D : Finset ι} (ad : F.admissible D) :
    F.info D ≤ min (F.info F.roots) (F.limited L D) := by
  refine le_min (F.mono ad F.top (F.within ad)) (le_min (F.cap ad) ?_)
  have u := F.union ad al
  have q := (F.mono ad u subset_union_left).trans (F.increment al u subset_union_right)
  have e : (D ∪ L) \ L = D \ L := by ext; simp; tauto
  rwa [e] at q

theorem smaller_cost {D P : Finset ι} (ad : F.admissible D) (ap : F.admissible P) :
    cost F.w (D \ L) ≤ cost F.w (P \ L) + cost F.w (D \ P) := by
  have d : Disjoint (P \ L) (D \ P) :=
    disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 (mem_sdiff.mp hi).1
  have sub : D \ L ⊆ P \ L ∪ D \ P := by
    intro i hi
    simp only [mem_union,mem_sdiff] at hi ⊢
    tauto
  have pos : ∀ i ∈ P \ L ∪ D \ P, 0 ≤ F.w i := by
    intro i hi
    apply le_of_lt
    apply F.positive
    rcases mem_union.mp hi with m | m
    · exact F.within ap (mem_sdiff.mp m).1
    exact F.within ad (mem_sdiff.mp m).1
  simpa only [cost,sum_union d] using cost_mono sub pos

theorem witness_cap (remove : F.Removable) {D : Finset ι} (ad : F.admissible D)
    (bad : F.Short L D) :
    ∃ P, F.Bad L P ∧ F.info (D ∪ P) = F.info D := by
  obtain ⟨top,h⟩ := lt_min_iff.mp bad
  obtain ⟨one,two⟩ := lt_min_iff.mp h
  obtain ⟨P,cl,ord,know,paid⟩ := F.minimum remove ad
  have ap := F.closed_adm cl
  have small := F.mono ap (F.union ad ap) subset_union_right
  have total : cost F.w D ≤ cost F.w P + cost F.w (D \ P) := by
    simpa [cost] using F.smaller_cost (∅ : Finset ι) ad ap
  have rem := F.smaller_cost L ad ap
  exact ⟨P,⟨cl,ord,lt_min (by linarith) (lt_min (by linarith) (by linarith))⟩,know⟩

end FlagRecovery.Price.Family
