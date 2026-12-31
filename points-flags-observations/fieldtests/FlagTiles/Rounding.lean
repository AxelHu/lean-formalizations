import FlagTiles.Shears

/-! # A unique integral anchor by right-to-left rounding -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Column

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}

def After (Z : Frame d) (n : ℕ) :=
  ∀ i j : Fin d, n ≤ j.val → j < i → Z.val i j ∈ Ico (0:ℝ) 1

theorem column (hX : CutRecovery.Lower X) (j : Fin d)
    (h : After X (j.val+1)) (s : Finset (Fin d)) :
    ∃ M : Frame d, Integral M ∧ After (M⁻¹ * X) (j.val+1) ∧
      ∀ i ∈ s, j < i → (M⁻¹ * X).val i j ∈ Ico (0:ℝ) 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,integral_one,by simpa using h,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨M,hM,ha,hs⟩ := ih
    by_cases hij : j < i
    · let Z := M⁻¹ * X
      let z : ℤ := ⌊Z.val i j⌋
      have hZ := lower_mul (lower_inv hM.lower) hX
      refine ⟨M * shear hij z,hM.mul (integral_shear hij z),?_⟩
      rw [mul_inv_rev,mul_assoc]
      constructor
      · intro a b hb hba
        rw [shear_row,hZ.left j b (show j < b from hb),mul_zero,sub_zero,ite_self]
        exact ha a b hb hba
      · intro a hmem _
        rw [shear_row]
        rcases Finset.mem_insert.mp hmem with h'|h'
        · subst a
          rw [if_pos rfl,hZ.unit,mul_one]
          exact ⟨Int.fract_nonneg (Z.val i j),Int.fract_lt_one (Z.val i j)⟩
        · rw [if_neg (show a ≠ i from fun he ↦ hi (he ▸ h'))]
          exact hs a h' (by assumption)
    · refine ⟨M,hM,ha,?_⟩
      intro a hmem hja
      rcases Finset.mem_insert.mp hmem with h'|h'
      · exact (hij (h' ▸ hja)).elim
      · exact hs a h' hja

end Column

section Existence

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}

lemma partial_fit (hX : CutRecovery.Lower X) (n : ℕ) (hn : n ≤ d) :
    ∃ M : Frame d, Integral M ∧ After (M⁻¹ * X) n := by
  refine Nat.decreasingInduction (motive := fun m _ ↦
    ∃ M : Frame d, Integral M ∧ After (M⁻¹ * X) m) ?_ ?_ hn
  · rintro l hl ⟨M,hM,hm⟩
    let j : Fin d := ⟨l,hl⟩
    obtain ⟨N,hN,ha,hb⟩ := column (lower_mul (lower_inv hM.lower) hX) j hm Finset.univ
    refine ⟨M*N,hM.mul hN,?_⟩
    rw [mul_inv_rev,mul_assoc]
    intro i k hk hki
    rcases eq_or_lt_of_le hk with h|h
    · have he : k = j := Fin.ext h.symm
      subst k
      exact hb i (Finset.mem_univ i) hki
    · exact ha i k h hki
  · exact ⟨1,integral_one,fun _ j hj ↦ (Nat.not_le_of_lt j.isLt hj).elim⟩

theorem exists_fit (hX : CutRecovery.Lower X) : ∃ M, Fits X M := by
  obtain ⟨M,hM,he⟩ := partial_fit hX 0 (Nat.zero_le d)
  exact ⟨M,hM,fun a b ↦ he a b (Nat.zero_le _)⟩

end Existence

section Unique

open Finset
variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}

lemma last_entry (hM : CutRecovery.Lower M) (hZ : CutRecovery.Lower Z) (h : j < i)
    (hh : ∀ k, j < k → k < i → M.val i k = 0) :
    (M*Z).val i j = Z.val i j + M.val i j := by
  rw [Units.val_mul,Matrix.mul_apply,← sum_erase_add _ _ (mem_univ i),
    sum_eq_single_of_mem j (mem_erase.mpr ⟨h.ne,mem_univ _⟩)]
  · rw [hZ.unit,hM.unit,one_mul,mul_one,add_comm]
  · intro k hk hkj
    rcases lt_or_gt_of_ne hkj with hl|hl
    · rw [hZ.left k j hl,mul_zero]
    rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with he|he
    · rw [hh k hl he,zero_mul]
    · rw [hM.left i k he,zero_mul]

theorem trivial_shift (hM : Integral M) (hZ : CutRecovery.Lower Z)
    (h : Box Z) (h' : Box (M*Z)) : M = 1 := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  change M.val i j = (1 : Atlas.Square (Fin d)) i j
  rcases lt_trichotomy i j with hij|hij|hij
  · rw [hM.lower.left i j hij,Matrix.one_apply_ne hij.ne]
  · subst j
    rw [hM.lower.unit,Matrix.one_apply_eq]
  rw [Matrix.one_apply_ne hij.ne']
  by_contra hn
  let s := univ.filter fun k ↦ k < i ∧ M.val i k ≠ 0
  have hs : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hij,hn⟩⟩
  let b := s.max' hs
  obtain ⟨hb,hnz⟩ := (mem_filter.mp (s.max'_mem hs)).2
  have high (k : Fin d) (hk : b < k) (hki : k < i) : M.val i k = 0 := by
    by_contra hne
    exact hk.not_ge (le_max' s k (mem_filter.mpr ⟨mem_univ _,hki,hne⟩))
  have hp := Int.floor_eq_zero_iff.mpr (h' i b hb)
  obtain ⟨z,hz⟩ := hM.whole i b
  rw [last_entry hM.lower hZ hb high,← hz,Int.floor_add_intCast,
    Int.floor_eq_zero_iff.mpr (h i b hb),zero_add] at hp
  exact hnz (hz.symm.trans (by rw [hp,Int.cast_zero]))

theorem unique_fit (hX : CutRecovery.Lower X) (hm : Fits X M) (hn : Fits X N) : M = N := by
  have hh : Box ((M⁻¹ * N) * (N⁻¹ * X)) := by
    simpa only [mul_assoc,mul_inv_cancel_left] using hm.2
  exact (inv_mul_eq_one.mp (trivial_shift (hm.1.inv.mul hn.1)
    (lower_mul (lower_inv hn.1.lower) hX) hn.2 hh))

end Unique

end FlagTiles
end
