module
public import FractionalOrbit.ExtremeDensity
public import FractionalOrbit.MaximalSum

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The coefficient used in the local-ratio proof. The same coefficients
appear in the recent weighted matchoid bound; here they are justified by
dimension-valued tight chains and an actual direct sum of subspaces. -/
def roundFactor (r : ℕ) : ℚ := (r : ℚ) - 1 + 1 / (r : ℚ)

theorem roundFactor_nonneg {r : ℕ} (hr : 0 < r) : 0 ≤ roundFactor r := by
  have hh : (1 : ℚ) ≤ r := by exact_mod_cast hr
  exact add_nonneg (sub_nonneg.mpr hh) (by positivity)

/-- Weighted integrality bound for the dimension-constraint packing polytope.
This consumes the actual subspace dimension inequalities, not a presumed
matroid or a separate approximation oracle. -/
theorem weighted_rounding_finset (U : ι → Submodule K V) (r : ℕ)
    (hr : 0 < r) (hrU : ∀ i, finrank K (U i) = r)
    (S : Finset ι) (c x0 : ι → ℚ)
    (hc : ∀ i ∈ S, 0 < c i) (hx0 : ∀ i ∈ S, 0 ≤ x0 i)
    (hf0 : ∀ A : Submodule K V,
      ∑ i ∈ S, x0 i * (profile U A i : ℚ) ≤ (finrank K A : ℚ)) :
    ∃ J : Finset ι, J ⊆ S ∧ DirectRank U r J ∧
      (∑ i ∈ S, c i * x0 i) ≤ roundFactor r * ∑ i ∈ J, c i := by
  classical
  have hrp : 0 < (r : ℚ) := by exact_mod_cast hr
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
  have hα := roundFactor_nonneg hr
  induction hn : S.card using Nat.strong_induction_on generalizing S c x0 with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · let U' : S → Submodule K V := fun i => U i.val
      let c' : S → ℚ := fun i => c i.val
      let x0' : S → ℚ := fun i => x0 i.val
      have hu' (i : S) : 0 < finrank K (U' i) := by
        change 0 < finrank K (U i.val)
        rw [hrU]
        exact hr
      have hpack0 : feasible U' x0' := by
        intro A
        change (∑ i : S, x0 i.val * (profile U A i.val : ℚ)) ≤ _
        rw [← Finset.sum_subtype S (fun _ => Iff.rfl)
          (fun i => x0 i * (profile U A i : ℚ))]
        exact hf0 A
      obtain ⟨w,hw,hfw,hwc,hnull⟩ :=
        select_weighted_packing U' c' x0' hu' (fun i => hx0 i.val i.property) hpack0
      let x : ι → ℚ := fun i => if h : i ∈ S then w ⟨i,h⟩ else 0
      have hxmem (i : S) : x i.val = w i := by simp [x,i.property]
      have hx (i : ι) (hi : i ∈ S) : 0 ≤ x i := by simpa [x,hi] using hw ⟨i,hi⟩
      have ht (g : ι → ℚ) : (∑ i ∈ S, x i * g i) =
          ∑ i : S, w i * g i.val := by
        rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
        apply Finset.sum_congr rfl
        intro i _
        rw [hxmem i]
      have hpack (A : Submodule K V) :
          ∑ i ∈ S, x i * (profile U A i : ℚ) ≤ (finrank K A : ℚ) := by
        rw [ht]
        exact hfw A
      have hobjective : (∑ i ∈ S, c i * x0 i) ≤ ∑ i ∈ S, c i * x i := by
        simp_rw [mul_comm (c _)]
        have hL : (∑ i ∈ S, x0 i * c i) = ∑ i : S, x0 i.val * c i.val :=
          Finset.sum_subtype S (fun _ => Iff.rfl) _
        rw [hL, ht]
        simpa [c',x0',mul_comm] using hwc
      have hdensity := extreme_support_density U' r (fun i => hrU i.val) w hw hfw hnull
      have hdens : ∑ i ∈ S, x i ≤ (r : ℚ) * ∑ i ∈ S, (x i)^2 := by
        have h1 := ht (fun _ => 1)
        have h2 := ht x
        simp only [mul_one] at h1
        simp_rw [hxmem] at h2
        simp only [← pow_two] at h2
        rw [h1,h2]
        exact hdensity
      have hxle (i : ι) (hi : i ∈ S) : x i ≤ 1 := by
        have hh := Finset.single_le_sum
          (s := S) (f := fun j => x j * (profile U (U i) j : ℚ))
          (fun j hj => mul_nonneg (hx j hj) (by positivity)) hi
        have he : profile U (U i) i = r := by
          unfold profile
          rw [inf_idem,hrU]
        rw [he] at hh
        have hu := hpack (U i)
        rw [hrU] at hu
        exact (mul_le_mul_iff_right₀ hrp).1 (by simpa [mul_comm] using hh.trans hu)
      let d : ι → ℚ := fun i => (r : ℚ) - ((r : ℚ)-1)*x i
      have hd1 (i : ι) (hi : i ∈ S) : 1 ≤ d i := by
        dsimp [d]
        nlinarith [mul_le_mul_of_nonneg_left (hxle i hi) (sub_nonneg.mpr hr1)]
      have hdot : (∑ i ∈ S, d i * x i) ≤ roundFactor r * ∑ i ∈ S, x i := by
        have hsq : (∑ i ∈ S, x i)/(r : ℚ) ≤ ∑ i ∈ S, (x i)^2 := by
          apply (div_le_iff₀ hrp).2
          simpa [mul_comm] using hdens
        have hsq' := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hr1)
        have hsum : (∑ i ∈ S, d i*x i) =
            (r : ℚ)*(∑ i ∈ S, x i) - ((r : ℚ)-1)*∑ i ∈ S, (x i)^2 := by
          dsimp [d]
          simp_rw [sub_mul, mul_assoc, ← pow_two, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsum]
        unfold roundFactor
        calc
          _ ≤ (r : ℚ)*(∑ i ∈ S, x i) - ((r : ℚ)-1)*((∑ i ∈ S, x i)/(r : ℚ)) :=
            sub_le_sub_left hsq' _
          _ = _ := by field_simp; ring
      let Q := S.image (fun i => c i / d i)
      have hQ : Q.Nonempty := hS.image _
      let lam := Q.min' hQ
      obtain ⟨i0,hi0,he0⟩ := Finset.mem_image.mp (Finset.min'_mem Q hQ)
      change c i0 / d i0 = lam at he0
      have hlam : 0 < lam := by
        rw [← he0]
        exact div_pos (hc i0 hi0) (lt_of_lt_of_le zero_lt_one (hd1 i0 hi0))
      let b : ι → ℚ := fun i => c i - lam*d i
      have hb (i : ι) (hi : i ∈ S) : 0 ≤ b i := by
        have hdpos : 0 < d i := lt_of_lt_of_le zero_lt_one (hd1 i hi)
        have hh : lam ≤ c i/d i := Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
        dsimp [b]
        exact sub_nonneg.mpr ((le_div_iff₀ hdpos).1 hh)
      have hb0 : b i0 = 0 := by
        dsimp [b]
        rw [← he0, div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (hd1 i0 hi0))), sub_self]
      let R := S.filter (fun i => 0 < b i)
      have hRS : R ⊆ S := Finset.filter_subset _ _
      have hRlt : R.card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hRS,?_⟩
        intro he
        have hmem : i0 ∈ R := he.symm ▸ hi0
        exact (not_lt_of_ge (le_of_eq hb0)) (Finset.mem_filter.mp hmem).2
      have hfR (A : Submodule K V) :
          ∑ i ∈ R, x i * (profile U A i : ℚ) ≤ (finrank K A : ℚ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hRS
          (fun i hi _ => mul_nonneg (hx i hi) (by positivity))).trans (hpack A)
      obtain ⟨J0,hJ0R,hJ0,hJ0b⟩ := ih R.card hRlt R b x
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i hi => hx i (hRS hi)) hfR rfl
      have hJ0S := hJ0R.trans hRS
      obtain ⟨J,hJJ,hJS,hJ,hmax⟩ := maximal_direct_rank U r hr hrU S J0 hJ0S hJ0
      have hbsum : (∑ i ∈ S, b i*x i) = ∑ i ∈ R, b i*x i := by
        symm
        apply Finset.sum_subset hRS
        intro i hi hnmem
        have hzero : b i = 0 := le_antisymm (le_of_not_gt (fun hp => hnmem (by simp [R,hi,hp]))) (hb i hi)
        simp [hzero]
      have hbJ : (∑ i ∈ S, b i*x i) ≤ roundFactor r * ∑ i ∈ J, b i := by
        rw [hbsum]
        exact hJ0b.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hJJ (fun i hi _ => hb i (hJS hi))) hα)
      let A := J.sup U
      have hdiag (i : ι) (hi : i ∈ J) : profile U A i = r := by
        unfold profile A
        rw [inf_eq_left.mpr (Finset.le_sup hi),hrU]
      have hjdim : finrank K A = r * J.card := hJ
      have hSJ1 : (∑ i ∈ S \ J, x i) ≤
          ∑ i ∈ S \ J, x i*(profile U A i : ℚ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiS := (Finset.mem_sdiff.mp hi).1
        have hm : (1 : ℚ) ≤ (profile U A i : ℚ) := by exact_mod_cast hmax i hiS
        simpa using mul_le_mul_of_nonneg_left hm (hx i hiS)
      have hSJ2 : (∑ i ∈ J, x i*(profile U A i : ℚ)) = (r : ℚ)*∑ i ∈ J, x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hdiag i hi,mul_comm]
      have hh := hpack A
      rw [← Finset.sum_sdiff (f := fun i => x i*(profile U A i : ℚ)) hJS,
        hSJ2, hjdim, Nat.cast_mul] at hh
      have hsumx := Finset.sum_sdiff (f := x) hJS
      have hclosure : (∑ i ∈ S, x i) ≤ ∑ i ∈ J, d i := by
        have hsumd : (∑ i ∈ J, d i) =
            (r : ℚ)*(J.card : ℚ)-((r : ℚ)-1)*∑ i ∈ J, x i := by
          simp [d,Finset.sum_sub_distrib,← Finset.mul_sum,nsmul_eq_mul,mul_comm]
        rw [hsumd]
        nlinarith
      have hcxsum : (∑ i ∈ S, c i * x i) =
          (∑ i ∈ S, b i * x i) + lam * ∑ i ∈ S, d i * x i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [b]
        ring
      have hcJsum : (∑ i ∈ J, c i) =
          (∑ i ∈ J, b i) + lam * ∑ i ∈ J, d i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [b]
        ring
      have hloss := hdot.trans (mul_le_mul_of_nonneg_left hclosure hα)
      refine ⟨J,hJS,hJ,hobjective.trans ?_⟩
      rw [hcxsum,hcJsum]
      have hmul := mul_le_mul_of_nonneg_left hloss hlam.le
      nlinarith only [hbJ,hmul]
    · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩ <;> simp [DirectRank]

end DotExplore.Packing

end
