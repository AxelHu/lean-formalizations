import SharpSpeed
import SharpSpan
import Mathlib.Probability.Independence.InfinitePi

/-!
## The two-sided iid driving space

Time zero contains an entire independent one-sided sequence. Only the
first excursion of each sequence will enter the return matrices.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape

variable {D F : Type*} [MeasurableSpace D] [MeasurableSpace F]
    (ν : Measure D) [IsProbabilityMeasure ν]

theorem reindex {J K : Type*} {e : K → J} (he : Function.Injective e) :
    MeasurePreserving (fun (x : J → D) i => x (e i))
      (Measure.infinitePi (fun _ : J => ν)) (Measure.infinitePi (fun _ : K => ν)) := by
  have ind : iIndepFun (fun j (x : J → D) => x j) (Measure.infinitePi (fun _ : J => ν)) :=
    iIndepFun_infinitePi (P := fun _ : J => ν) (X := fun _ => id) (fun _ => measurable_id)
  refine ⟨measurable_pi_lambda _ fun i => measurable_pi_apply (e i),?_⟩
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => measurable_pi_apply (e i))).mp (ind.precomp he)]
  congrm Measure.infinitePi fun i => ?_
  exact Measure.infinitePi_map_eval _ (e i)

theorem observe {J : Type*} {g : D → F} (hg : Measurable g) :
    MeasurePreserving (fun (x : J → D) i => g (x i))
      (Measure.infinitePi (fun _ : J => ν)) (Measure.infinitePi (fun _ : J => ν.map g)) :=
  ⟨measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i),
   Measure.infinitePi_map_pi (fun _ : J => ν) (f := fun _ => g) (fun _ => hg)⟩

abbrev Law := Measure.infinitePi (fun _ : ℤ => ν)

def shift : (ℤ → D) ≃ᵐ (ℤ → D) where
  toFun := fun x i => x (i+1)
  invFun := fun x i => x (i-1)
  left_inv := fun x => by ext i; simp
  right_inv := fun x => by ext i; simp
  measurable_toFun := measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)
  measurable_invFun := measurable_pi_lambda _ fun i => measurable_pi_apply (i-1)

theorem shift_law : MeasurePreserving shift (Law ν) (Law ν) :=
  reindex ν (e := fun i : ℤ => i+1) (fun _ _ h => add_right_cancel h)

theorem shift_iter (x : ℤ → D) (n : ℕ) (i : ℤ) : shift^[n] x i = x (i+n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    change x (i+n+1) = _
    congr 1
    omega

abbrev field (s : Set ℤ) : MeasurableSpace (ℤ → D) :=
  ⨆ i ∈ s, MeasurableSpace.comap (fun x : ℤ → D => x i) inferInstance

theorem field_le (s : Set ℤ) : field (D := D) s ≤ (inferInstance : MeasurableSpace (ℤ → D)) :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

theorem coord {s : Set ℤ} {i : ℤ} (hi : i ∈ s) :
    Measurable[field s] (fun x : ℤ → D => x i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)

theorem field_mono {s t : Set ℤ} (h : s ⊆ t) : field (D := D) s ≤ field t :=
  iSup₂_le fun _ hi => (coord (h hi)).comap_le

theorem field_comap (s : Set ℤ) (e : ℤ → ℤ) :
    (field (D := D) s).comap (fun x i => x (e i)) = field (e '' s) := by
  simp only [field,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def]
  apply le_antisymm
  · exact iSup₂_le fun i hi => le_iSup₂_of_le (e i) (Set.mem_image_of_mem _ hi) le_rfl
  · refine iSup₂_le ?_
    rintro _ ⟨i,hi,rfl⟩
    exact le_iSup₂_of_le i hi le_rfl

theorem field_indep {s t : Set ℤ} (h : Disjoint s t) :
    Indep (field s) (field t) (Law ν) := by
  have ind : iIndepFun (fun i (x : ℤ → D) => x i) (Law ν) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => ν) (X := fun _ => id) (fun _ => measurable_id)
  exact indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) ind h

def past : Past (ℤ → D) := ⟨field {i | i < 0}⟩
def future : Past (ℤ → D) := ⟨field {i | 0 < i}⟩

theorem next : (past (D := D)).sets.comap shift = field {i | i ≤ 0} := by
  rw [past,show (⇑(shift (D := D))) = (fun x i => x (i+1)) from rfl,field_comap]
  congr 1
  ext i
  simp only [Set.mem_image,Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨i-1, by omega, by omega⟩

theorem prev : (future (D := D)).sets.comap shift.symm = field {i | 0 ≤ i} := by
  rw [future,show (⇑(shift (D := D)).symm) = (fun x i => x (i-1)) from rfl,field_comap]
  congr 1
  ext i
  simp only [Set.mem_image,Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨i+1, by omega, by omega⟩

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
