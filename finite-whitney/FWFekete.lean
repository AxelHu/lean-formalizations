import FWDepth
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {ι X : Type*} [DecidableEq ι] [MetricSpace X]
  {s : Finset ι} {v w : ι → X}

/-- Squared Vandermonde volume in a metric space, with ordered pairs. -/
def volumeSq (s : Finset ι) (v : ι → X) : ℝ :=
  ∏ i ∈ s, ∏ j ∈ s.erase i, dist (v i) (v j)

lemma volumeSq_congr (h : ∀ i ∈ s, v i = w i) : volumeSq s v = volumeSq s w :=
  prod_congr rfl fun i hi => prod_congr rfl fun j hj => by
    rw [h i hi,h j (mem_of_mem_erase hj)]

lemma volumeSq_pos (hinj : Set.InjOn v s) : 0 < volumeSq s v :=
  prod_pos fun _ hi => prod_pos fun _ hj =>
    dist_pos.mpr ((hinj.ne (mem_of_mem_erase hj) hi (ne_of_mem_erase hj)).symm)

lemma inj_of_volumeSq (h : 0 < volumeSq s v) : Set.InjOn v s := by
  intro i hi j hj he
  by_contra hh
  apply h.ne'
  apply prod_eq_zero hi
  apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hh,hj⟩)
  rw [he, dist_self]

lemma volumeSq_split (v : ι → X) {i : ι} (hi : i ∈ s) :
    volumeSq s v = volumeSq (s.erase i) v * (∏ j ∈ s.erase i, dist (v i) (v j))^2 := by
  unfold volumeSq
  rw [← prod_erase_mul s (fun a => ∏ j ∈ s.erase a, dist (v a) (v j)) hi, pow_two, ← mul_assoc]
  apply congrArg (fun x : ℝ => x * ∏ j ∈ s.erase i, dist (v i) (v j))
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have hne := ne_of_mem_erase hj
  have he : (s.erase i).erase j = (s.erase j).erase i := by
    ext k
    simp only [mem_erase]
    tauto
  rw [he, dist_comm (v i) (v j), prod_erase_mul (s.erase j) (fun x => dist (v j) (v x)) (mem_erase.mpr ⟨hne.symm,hi⟩)]

lemma volumeSq_continuous (s : Finset ι) :
    Continuous (fun v : ι → X => volumeSq s v) :=
  continuous_finset_prod _ fun i _ => continuous_finset_prod _ fun j _ =>
    (continuous_apply i).dist (continuous_apply j)

theorem replace_one {A : Set X} (hv : ∀ i, v i ∈ A) (hinj : Set.InjOn v s)
    (hmax : ∀ w : ι → X, (∀ i, w i ∈ A) → volumeSq s w ≤ volumeSq s v)
    {i : ι} (hi : i ∈ s) {x : X} (hx : x ∈ A) :
    ∏ j ∈ s.erase i, dist x (v j) ≤ ∏ j ∈ s.erase i, dist (v i) (v j) := by
  let w := Function.update v i x
  have he (j) (hj : j ∈ s.erase i) : w j = v j := Function.update_of_ne (ne_of_mem_erase hj) _ _
  have hw (j) : w j ∈ A := by
    by_cases hj : j = i
    · simpa [hj,w]
    · simpa [w,hj] using hv j
  have hp : ∏ j ∈ s.erase i, dist (w i) (w j) = ∏ j ∈ s.erase i, dist x (v j) :=
    prod_congr rfl fun j hj => by rw [he j hj,show w i = x by simp [w]]
  have hm := hmax w hw
  rw [volumeSq_split w hi, volumeSq_split v hi, volumeSq_congr he, hp] at hm
  exact le_of_sq_le_sq (le_of_mul_le_mul_left hm
    (volumeSq_pos (hinj.mono (by exact_mod_cast erase_subset i s))))
    (prod_nonneg fun _ _ => dist_nonneg)

theorem fekete {A : Set X} (hc : IsCompact A) (hi : A.Infinite) (n : ℕ) :
    ∃ v : Fin n → X, (∀ i, v i ∈ A) ∧ Function.Injective v ∧
      ∀ i, ∀ x ∈ A, ∏ j ∈ univ.erase i, dist x (v j) ≤
        ∏ j ∈ univ.erase i, dist (v i) (v j) := by
  let e := hi.natEmbedding A
  let z : Fin n → X := fun i => e i.val
  have hz (i) : z i ∈ A := (e i.val).property
  have hinj : Function.Injective z :=
    fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  have hp : IsCompact {v : Fin n → X | ∀ i, v i ∈ A} :=
    isCompact_pi_infinite (s := fun _ => A) fun _ => hc
  obtain ⟨v,hv,hm⟩ := hp.exists_isMaxOn ⟨z,hz⟩ (volumeSq_continuous univ).continuousOn
  have hv' := inj_of_volumeSq ((volumeSq_pos (hinj.injOn (s := (univ : Finset (Fin n))))).trans_le
    (hm (a := z) hz))
  exact ⟨v,hv,fun i j h => hv' (mem_univ i) (mem_univ j) h,fun i _ hx =>
    replace_one hv hv' (fun _ hw => hm hw) (mem_univ i) hx⟩

end FiniteWhitney
