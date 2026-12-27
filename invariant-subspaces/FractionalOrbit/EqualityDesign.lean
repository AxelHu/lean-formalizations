module
public import FractionalOrbit.OverlapRows
public import FractionalOrbit.PackingBest
public import FractionalOrbit.PackingCount

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι]

omit [FiniteDimensional K V] in
/-- At the putative maximal mass, every weight is at most 1/r. -/
theorem packing_eq_coordinate_le (U : ι → Submodule K V) (r t : ℕ)
    (ht : 0 < t) (htr : t < r)
    (hrU : ∀ i, finrank K (U i) = r)
    (hinter : ∀ i j, t ≤ finrank K (U i ⊓ U j : Submodule K V))
    (x : ι → ℚ) (hx : ∀ i, 0 ≤ x i) (hf : feasible U x)
    (heq : ∑ i, x i = ((r : ℚ)-1)/(t:ℚ)+1/(r:ℚ)) :
    ∀ i, x i ≤ 1/(r:ℚ) := by
  classical
  have hr : 0 < (r:ℚ) := by exact_mod_cast (show 0<r by omega)
  have ht' : 0 < (t:ℚ) := by exact_mod_cast ht
  have hrt : 0 < (r:ℚ)-(t:ℚ) := sub_pos.mpr (by exact_mod_cast htr)
  intro i
  have hsum : (∑ j ∈ Finset.univ.erase i, x j*(t:ℚ)) ≤
       ∑ j ∈ Finset.univ.erase i, x j*(profile U (U i) j:ℚ) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
       (by exact_mod_cast hinter j i) (hx j))
  have hi := hf (U i)
  unfold rowValue at hi
  have hdiag : profile U (U i) i = r := by unfold profile; rw [show U i ⊓ U i = U i from inf_idem _,hrU]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),hdiag,hrU] at hi
  rw [← Finset.sum_mul] at hsum
  have hh := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  have hmain : (t:ℚ)*(∑ j,x j)+((r:ℚ)-t)*x i≤r := by
    rw [← hh]
    linarith
  have hα : (t:ℚ)*(((r:ℚ)-1)/t+1/(r:ℚ))+((r:ℚ)-t)*(1/(r:ℚ))=r := by
    field_simp
    ring
  rw [heq] at hmain
  apply (mul_le_mul_iff_left₀ hrt).1
  linarith

/-- Equality for an extreme positive packing forces an actual 0/1 incidence
matrix with regular rows and columns, and pairwise intersection at least t.
The pairwise overlap is derived from the true subspace flag. -/
theorem positive_extreme_incidence (U : ι → Submodule K V) (r t : ℕ)
    (ht : 0 < t) (htr : t < r)
    (hrU : ∀ i, finrank K (U i) = r)
    (hinter : ∀ i j, t ≤ finrank K (U i ⊓ U j : Submodule K V))
    (x : ι → ℚ) (hx : ∀ i, 0 < x i) (hf : feasible U x)
    (heq : ∑ i, x i = ((r : ℚ)-1)/(t:ℚ)+1/(r:ℚ))
    (hnull : ∀ z : ι → ℚ, (∀ A, tight U x A → rowValue z (profile U A) = 0) → z = 0) :
    (∀ i, x i = 1/(r:ℚ)) ∧
    (Fintype.card ι : ℚ) = (r:ℚ)*(((r:ℚ)-1)/(t:ℚ)+1/(r:ℚ)) ∧
    ∃ a : Fin (Fintype.card ι) → ι → ℕ,
      (∀ j i, a j i ≤ 1) ∧
      (∀ j, ∑ i, a j i = r) ∧
      (∀ i, ∑ j, a j i = r) ∧
      (∀ i l, t ≤ ∑ j, min (a j i) (a j l)) := by
  classical
  have hr : 0 < (r:ℚ) := by exact_mod_cast (show 0<r by omega)
  obtain ⟨A,hA,htop,⟨k,rows,d,hrows,hdim,hle,hpair,hcols,hann⟩⟩ :=
    overlap_rows_all U x hx hf
  let M : (ι → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun z j => rowValue z (rows j)
      map_add' := by
        intro z z'
        ext j
        exact (rowLinear (rows j)).map_add z z'
      map_smul' := by
        intro c z
        ext j
        exact (rowLinear (rows j)).map_smul c z }
  have hM : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    apply hnull z
    intro C hC
    exact hann z (fun j => congrFun hz j) C (htop C hC) hC
  have hcard : Fintype.card ι ≤ k := by
    have hh := LinearMap.finrank_le_finrank_of_injective hM
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hh
  have h1 : ∀ i, x i ≤ 1/(r:ℚ) :=
    packing_eq_coordinate_le U r t ht htr hrU hinter x (fun i => (hx i).le) hf heq
  have hmass : (r:ℚ)*∑ i,x i ≤ Fintype.card ι := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      (f := fun i => (r:ℚ)*x i) (g := fun _ => (1:ℚ))
      (fun i _ => (mul_le_mul_of_nonneg_left (h1 i) hr.le).trans_eq (by field_simp))
    simpa [Finset.mul_sum] using hsum
  have hkd : k ≤ finrank K A := by
    rw [← hdim]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun j _ => (hrows j).1)
  have hAR : (finrank K A:ℚ) ≤ (r:ℚ)*∑ i,x i := by
    rw [← show rowValue x (profile U A) = (finrank K A:ℚ) from hA]
    unfold rowValue
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      rw [mul_comm (r:ℚ)]
      apply mul_le_mul_of_nonneg_left _ (hx i).le
      exact_mod_cast (show profile U A i ≤ r from
        (Submodule.finrank_mono (inf_le_left : U i ⊓ A ≤ U i)).trans_eq (hrU i)))
  have hcardQ : (Fintype.card ι:ℚ) ≤ k := by exact_mod_cast hcard
  have hkQ : (k:ℚ) ≤ finrank K A := by exact_mod_cast hkd
  have hk : k = Fintype.card ι := by exact_mod_cast (show (k:ℚ)=(Fintype.card ι:ℚ) by linarith)
  have hAeq : finrank K A = k := by exact_mod_cast (show (finrank K A:ℚ)=(k:ℚ) by linarith)
  have hxeq : ∀ i, x i=1/(r:ℚ) := by
    intro i
    apply le_antisymm (h1 i)
    by_contra! hh
    have hlt : ∑ j,(r:ℚ)*x j < ∑ _ : ι,(1:ℚ) := by
      apply Finset.sum_lt_sum
      · intro j _
        exact (mul_le_mul_of_nonneg_left (h1 j) hr.le).trans_eq (by field_simp)
      · exact ⟨i,Finset.mem_univ _,(mul_lt_mul_of_pos_left hh hr).trans_eq (by field_simp)⟩
    simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hlt
    linarith
  have hd : ∀ j,d j=1 := by
    intro j
    have hj := (hrows j).1
    by_contra! hn
    have hlt : ∑ _ : Fin k,(1:ℕ) < ∑ j,d j :=
      Finset.sum_lt_sum (fun j _ => (hrows j).1) ⟨j,Finset.mem_univ _,by omega⟩
    simp [hdim,hAeq] at hlt
  have hcols' : ∀ i, profile U A i = r := by
    intro i
    have hi : profile U A i ≤ r :=
      (Submodule.finrank_mono (inf_le_left : U i ⊓ A ≤ U i)).trans_eq (hrU i)
    apply le_antisymm hi
    by_contra! hlt
    have hh : rowValue x (profile U A) < (r:ℚ)*∑ j,x j := by
      unfold rowValue
      rw [Finset.mul_sum]
      apply Finset.sum_lt_sum
      · intro j _
        rw [mul_comm (r:ℚ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast
          (show profile U A j ≤ r from (Submodule.finrank_mono
            (inf_le_left : U j ⊓ A ≤ U j)).trans_eq (hrU j))) (hx j).le
      · refine ⟨i,Finset.mem_univ _,?_⟩
        rw [mul_comm (r:ℚ)]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (hx i)
    rw [hA] at hh
    linarith
  have hall (i : ι) : U i ≤ A := by
    have hEq : U i ⊓ A = U i :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hrU i]; exact hcols' i)
    exact inf_eq_left.mp hEq
  have hrowSum (j : Fin k) : ∑ i, rows j i = r := by
    have hh := (hrows j).2
    rw [hd j] at hh
    unfold rowValue at hh
    simp_rw [hxeq,← Finset.mul_sum] at hh
    rw [← Nat.cast_sum] at hh
    field_simp at hh
    norm_num at hh
    exact_mod_cast hh
  refine ⟨hxeq,by rw [← heq]; linarith,?_⟩
  subst k
  refine ⟨rows,fun j i => (hle j i).trans_eq (hd j),hrowSum,fun i => (hcols i).trans (hcols' i),?_⟩
  intro i l
  have hp := hpair i l
  rw [inf_eq_left.mpr (inf_le_left.trans (hall i))] at hp
  exact (hinter i l).trans hp

end DotExplore.Packing

end
