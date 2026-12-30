import AugmentedCap
import AngleTests

/-!
Reduction when the linear observation is complete. We only need the
two-angle experiment for one exposed translation in each proper,
closed configuration with a nonempty suffix.
-/

noncomputable section
namespace FlagRecovery.Price.Family
open Finset

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
  (F : Family ι) (L : Finset ι)

def AngleInput (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∀ P, F.closed P → F.ordinary P → L ⊂ P → P ≠ F.roots →
    ∃ i ∈ P \ L, F.admissible (P.erase i) ∧
      Gain.Tests Ω ((F.info P - F.info (P.erase i)) / F.w i)

theorem pay_exposed {P : Finset ι} (cl : F.closed P) (ord : F.ordinary P)
    (angle : F.AngleInput L Ω) (sub : L ⊂ P) (ne : P ≠ F.roots) :
    ∃ i ∈ P \ L, F.admissible (P.erase i) ∧
      F.info (P.erase i) + F.w i ≤ F.info P := by
  obtain ⟨i,hi,ad,test⟩ := angle P cl ord sub ne
  have pos := F.positive i (F.within (F.closed_adm cl) (mem_sdiff.mp hi).1)
  have mono := F.mono ad (F.closed_adm cl) (erase_subset _ _)
  have one := test.full (div_nonneg (sub_nonneg.mpr mono) pos.le)
  exact ⟨i,hi,ad,by linarith only [(le_div_iff₀ pos).mp one]⟩

theorem expose_shorter {P : Finset ι} (bad : F.Bad L P)
    (angle : F.AngleInput L Ω) (sub : L ⊆ P) :
    ∃ A ⊂ P, L ⊆ A ∧ F.admissible A ∧ F.Short L A ∧ F.info A < F.info P := by
  obtain ⟨pc,po,loss⟩ := bad
  obtain ⟨top,fail⟩ := lt_min_iff.mp loss
  obtain ⟨full,linear⟩ := lt_min_iff.mp fail
  have proper : P ≠ F.roots := fun eq => top.ne (congrArg F.info eq)
  have larger : ¬P ⊆ L := by
    intro h
    have eq : P = L := Subset.antisymm h sub
    subst P
    simp [cost] at linear
  obtain ⟨i,hi,aa,pay⟩ := F.pay_exposed L pc po angle ⟨sub,larger⟩ proper
  obtain ⟨ip,il⟩ := mem_sdiff.mp hi
  have ls : L ⊆ P.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun e => il (e ▸ hj),sub hj⟩
  have eq : cost F.w (P.erase i) + F.w i = cost F.w P := sum_erase_add _ _ ip
  have rest : cost F.w (P.erase i \ L) + F.w i = cost F.w (P \ L) := by
    have e : P.erase i \ L = (P \ L).erase i := by ext; simp only [mem_erase,mem_sdiff]; tauto
    rw [e]
    exact sum_erase_add _ _ hi
  have pos := F.positive i (F.within (F.closed_adm pc) ip)
  exact ⟨_,erase_ssubset ip,ls,aa,lt_min (by linarith) (lt_min (by linarith) (by linarith)),by linarith⟩

end FlagRecovery.Price.Family
