module
public import CommutingLifts.LieVerticesSublattice

/-!
# Transporting a triangular minor across a change of basis labels
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Morse.Matching

variable {X Y K : Type} [Field K] {w : X → ℤ} {v : Y → ℤ}
    {d : Matrix X X K} {e : Matrix Y Y K} {n : ℤ} (a : Matching w d n)
    (f : X ≃ Y)

def inverseIndex (a : Matching w d n) (f : X ≃ Y) :
    {j : Y // a.up (f.symm j)} ≃ {i : X // a.up i} :=
  f.symm.subtypeEquiv (fun _ => Iff.rfl)

def transfer (a : Matching w d n) (f : X ≃ Y)
    (hw : ∀ i, v (f i) = w i) (hd : ∀ i j, e (f i) (f j) = d i j) :
    Matching v e n where
  up y := a.up (f.symm y)
  low i := f (a.low (a.inverseIndex f i))
  inj := f.injective.comp (a.inj.comp (a.inverseIndex f).injective)
  apart i := by rw [f.symm_apply_apply]; exact a.apart _
  lead i := by
    have h := a.lead (a.inverseIndex f i)
    rw [← hd] at h
    change e _ (f (f.symm i.val)) ≠ 0 at h
    rwa [f.apply_symm_apply] at h
  height i := a.height (a.inverseIndex f i)
  triangular i j h := by
    have he : d (a.low (a.inverseIndex f i)) (a.inverseIndex f j).val ≠ 0 := by
      rw [← hd]
      change e _ (f (f.symm j.val)) ≠ 0
      rwa [f.apply_symm_apply]
    exact (a.triangular _ _ he).imp_left (fun h => (a.inverseIndex f).injective h)
  degree y hy ht := by
    have hq : ∀ i, a.low i ≠ f.symm y := by
      intro i h
      apply ht ((a.inverseIndex f).symm i)
      rw [Equiv.apply_symm_apply,h,f.apply_symm_apply]
    simpa only [f.apply_symm_apply] using
      (hw (f.symm y)).trans (a.degree _ hy hq)

theorem transfer_critical
    (hw : ∀ i, v (f i) = w i) (hd : ∀ i j, e (f i) (f j) = d i j) (x : X) :
    (a.transfer f hw hd).Critical (f x) ↔ a.Critical x := by
  change (¬a.up (f.symm (f x)) ∧ ∀ i, f (a.low (a.inverseIndex f i)) ≠ f x) ↔ _
  rw [f.symm_apply_apply]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h i
    obtain ⟨j,rfl⟩ := (a.inverseIndex f).surjective i
    exact fun he => h j (congrArg f he)
  · exact fun h j he => h _ (f.injective he)

end Morse.Matching

end LieVertices

end
end CommutingLifts
