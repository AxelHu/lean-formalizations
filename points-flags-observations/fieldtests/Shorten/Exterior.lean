import Shorten.Graph

/-! # Projective lines and row replacement -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Shorten
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Likelihood Fibres Mesh

section Rays

open Matrix
variable {d : ℕ} {P Q : Frame d}

lemma proportional {J : Type*} [Fintype J] {x y : J → ℝ}
    (hx : x ≠ 0) (he : ∀ j k, x j * x k = y j * y k) :
    ∃ r : ℝ, x = r • y := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp fun h ↦ hx (funext h)
  refine ⟨y i / x i,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm,he]

lemma proportional_minor (h : flag P = flag Q) (i : Fin d) :
    ∃ r : ℝ, plucker P (initial i) = r • plucker Q (initial i) := by
  have h₁ : normal P (initial i) ≠ 0 := norm_ne_zero_iff.mp (by rw [normal_unit]; norm_num)
  obtain ⟨r,hr⟩ := proportional h₁ (fun j k ↦
    congrFun (congrFun (congrFun h i) j) k)
  let x := plucker P (initial i)
  let y := plucker Q (initial i)
  refine ⟨‖x‖ * r * ‖y‖⁻¹,?_⟩
  change x = _ • y
  rw [← smul_smul,← smul_smul,show ‖y‖⁻¹ • y = normal Q (initial i) from rfl,← hr]
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr (plucker_ne P (initial i))) x).symm

lemma sparse (h : flag P = flag Q) (i : Fin d) :
    ∀ t, t ≠ initial i → compound (level i) (Q⁻¹ * P : Frame d).val t (initial i) = 0 := by
  obtain ⟨r,hr⟩ := proportional_minor h i
  have he : plucker (Q⁻¹ * P) (initial i) = r • (Pi.single (initial i) 1 : Grade (Fin d) (level i) → ℝ) := by
    rw [plucker,Units.val_mul,compound_mul]
    change compound _ (Q⁻¹).val *ᵥ plucker P (initial i) = _
    rw [hr,mulVec_smul]
    change r • (compound _ (Q⁻¹).val * compound _ Q.val).col (initial i) = _
    rw [← compound_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,compound_one]
    rw [← mulVec_single_one,one_mulVec]
  intro t ht
  change plucker (Q⁻¹ * P) (initial i) t = 0
  rw [he,Pi.smul_apply,Pi.single_eq_of_ne ht,smul_zero]

lemma pivot (h : flag P = flag Q) (i : Fin d) :
    lead (Q⁻¹ * P : Frame d).val i ≠ 0 := by
  intro hh
  apply plucker_ne (Q⁻¹ * P) (initial i)
  funext t
  by_cases ht : t = initial i
  · subst t
    exact hh
  exact sparse h i t ht

end Rays

section Replacement

open Matrix
variable {d : ℕ} {T : Atlas.Square (Fin d)} {i j : Fin d}

def enumerate (j : Fin d) := powersetCard.ofFinEmbEquiv.symm (initial j)

lemma enumeration_le (j : Fin d) (k : Fin (level j)) : enumerate j k ≤ j :=
  (initial_mem j _).mp
    ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (initial j) _).mp ⟨k,rfl⟩)

lemma replacement (hij : j < i) :
    ∃ t : Grade (Fin d) (level j), t ≠ initial j ∧
      ∀ k, powersetCard.ofFinEmbEquiv.symm t k =
        if enumerate j k = j then i else enumerate j k := by
  let g := fun k ↦ if enumerate j k = j then i else enumerate j k
  have hg : StrictMono g := by
    intro k m h
    have hl := (enumerate j).strictMono h
    have hk := hl.trans_le (enumeration_le _ _)
    unfold g
    rw [if_neg hk.ne]
    split
    · exact hk.trans hij
    exact hl
  let u := OrderEmbedding.ofStrictMono g hg
  refine ⟨powersetCard.ofFinEmbEquiv u,?_,?_⟩
  · intro he
    obtain ⟨k,hk⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (initial j) j).mpr
      ((initial_mem j j).mpr le_rfl)
    have hs : u = enumerate j := by rw [enumerate,← he,Equiv.symm_apply_apply]
    have he' : g k = j := (congrArg (fun z ↦ z k) (show ⇑u = ⇑(enumerate j) from by rw [hs])).trans hk
    have h₀ : enumerate j k = j := hk
    rw [show g k = i by simp only [g,h₀,if_true]] at he'
    exact hij.ne he'.symm
  intro k
  rw [Equiv.symm_apply_apply]
  rfl

lemma replaces_nonzero (hij : j < i)
    (hpre : ∀ b, b < j → ∀ a, b < a → T a b = 0)
    (hp : lead T j ≠ 0) (h : T i j ≠ 0) :
    ∃ t : Grade (Fin d) (level j), t ≠ initial j ∧
      compound (level j) T t (initial j) ≠ 0 := by
  have h₀ (a) (ha : a ∈ initial j) (b) (_ : b ∈ initial j) (hba : b < a) : T a b = 0 :=
    hpre b (hba.trans_le ((initial_mem _ _).mp ha)) a hba
  rw [lead,principal _ h₀,Finset.prod_ne_zero_iff] at hp
  obtain ⟨t,ht,he⟩ := replacement hij
  refine ⟨t,ht,?_⟩
  rw [coefficient,← det_transpose,det_of_upperTriangular,Finset.prod_ne_zero_iff]
  · intro k hk
    change T (powersetCard.ofFinEmbEquiv.symm t k) (enumerate j k) ≠ 0
    rw [he]
    split
    · next hh => rw [hh]; exact h
    exact hp k hk
  intro k m hmk
  have hl := (enumerate j).strictMono hmk
  have hm := hl.trans_le (enumeration_le _ _)
  change T (powersetCard.ofFinEmbEquiv.symm t k) (enumerate j m) = 0
  rw [he]
  apply hpre _ hm
  split
  · exact hm.trans hij
  exact hl

end Replacement

end Shorten
end
