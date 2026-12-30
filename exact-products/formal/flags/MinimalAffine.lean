import FullLinear

/-!
At a minimal loss below the joint and linear caps, the complete
linear observation cannot have been reached. On every subconfiguration
the linear cap is therefore redundant.
-/

noncomputable section
namespace FlagRecovery.Price.Family
open Finset

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
  (F : Family ι) (L : Finset ι)

def LinearLaw : Prop :=
  ∀ A, F.admissible A → F.admissible (A ∩ L) ∧
    F.info (A ∩ L) = min (F.info L) (cost F.w (A ∩ L))

theorem cheap {P : Finset ι} (pc : F.closed P) (miss : ¬L ⊆ P)
    (al : F.admissible L) (lin : F.LinearLaw L) :
    cost F.w (P ∩ L) < F.info L := by
  obtain ⟨valid,eq⟩ := lin P (F.closed_adm pc)
  by_contra! paid
  apply miss
  exact F.known pc valid inter_subset_left al
    (by rw [union_eq_right.mpr inter_subset_right,eq,min_eq_left paid])

theorem single_budget {P D : Finset ι} (pc : F.closed P)
    (cheap : cost F.w (P ∩ L) < F.info L) (sub : D ⊆ P) :
    F.limited L D = cost F.w D := by
  have inc : D ∩ L ⊆ P ∩ L := inter_subset_inter sub Subset.rfl
  have bound := cost_mono inc (w := F.w)
    fun i hi => (F.positive i (F.within (F.closed_adm pc) (mem_inter.mp hi).1)).le
  rw [F.cap_form,min_eq_right (bound.trans cheap.le)]
  unfold cost
  rw [← sum_union]
  · congr 1; ext; simp; tauto
  exact disjoint_left.mpr fun i hi h => (mem_sdiff.mp hi).2 (mem_inter.mp h).2

theorem minimal_augmented (remove : F.Removable) (al : F.admissible L)
    (lin : F.LinearLaw L) (angle : F.AngleInput L Ω)
    {D : Finset ι} (ad : F.admissible D) (fail : F.Short L D) :
    ∃ P, F.Bad L P ∧ ¬L ⊆ P ∧ cost F.w (P ∩ L) < F.info L ∧ F.FilledBelow P := by
  classical
  have existsCard : ∃ n : ℕ, ∃ P, F.Bad L P ∧ P.card = n := by
    obtain ⟨P, hp, _⟩ := F.witness_cap L remove ad fail
    exact ⟨P.card, P, hp, rfl⟩
  obtain ⟨P,hp,card⟩ := Nat.find_spec existsCard
  have ap := F.closed_adm hp.1
  have forbid (A : Finset ι) (sub : A ⊆ P) (aa : F.admissible A)
      (small : F.Short L A) : F.info P ≤ F.info A := by
    obtain ⟨Q, bad, know⟩ := F.witness_cap L remove aa small
    have aq := F.closed_adm bad.1
    have inc := F.known hp.1 aa sub aq know
    have minimal : P.card ≤ Q.card :=
      card.trans_le (Nat.find_min' existsCard ⟨Q,bad,rfl⟩)
    have eq := eq_of_subset_of_card_le inc minimal
    have low := F.mono aq (F.union aa aq) subset_union_right
    rwa [know,eq] at low
  have miss : ¬L ⊆ P := by
    intro sub
    obtain ⟨A,proper,_,aa,small,strict⟩ := F.expose_shorter L hp angle sub
    exact strict.not_ge (forbid A proper.1 aa small)
  have bound := F.cheap L hp.1 miss al lin
  refine ⟨P,hp,miss,bound,?_⟩
  intro A sub aa
  apply le_antisymm (le_min (F.mono aa ap sub) (F.cap aa))
  by_contra! short
  obtain ⟨loss,fee⟩ := lt_min_iff.mp short
  have small : F.Short L A := by
    rw [Short,F.single_budget L hp.1 bound sub]
    exact lt_min (loss.trans_le (F.mono ap F.top (F.within ap))) fee
  exact loss.not_ge (forbid A sub aa small)

end FlagRecovery.Price.Family
