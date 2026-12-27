module
public import FractionalOrbit.WeightedBest

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι]

/-- Tight chain density: arbitrary-rank packing on its actual positive
support. The row count is bounded by column mass, not merely by r times
the total number of columns. -/
theorem extreme_support_density (U : ι → Submodule K V) (r : ℕ)
    (hrU : ∀ i, finrank K (U i) = r)
    (x : ι → ℚ) (hx : ∀ i, 0 ≤ x i) (hfx : feasible U x)
    (hnull : ∀ z : ι → ℚ, (∀ i, x i = 0 → z i = 0) →
      (∀ A, tight U x A → rowValue z (profile U A) = 0) → z = 0) :
    ∑ i, x i ≤ (r : ℚ) * ∑ i, x i ^ 2 := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i => 0 < x i)
  let U' : S → Submodule K V := fun i => U i.val
  let w : S → ℚ := fun i => x i.val
  have hw (i : S) : 0 < w i := (Finset.mem_filter.mp i.property).2
  have hsum (g : ι → ℚ) :
      (∑ i : S, x i.val * g i.val) = ∑ i, x i * g i := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => x i * g i)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hzero : x i = 0 := le_antisymm (by
      apply le_of_not_gt
      intro hh
      exact hi (by simp [hh])) (hx i)
    simp [hzero]
  have hsum' : (∑ i : S, w i) = ∑ i, x i := by
    simpa [w] using hsum (fun _ => 1)
  have hroweq (A : Submodule K V) :
      rowValue w (profile U' A) = rowValue x (profile U A) := by
    exact hsum (fun i => (profile U A i : ℚ))
  have hf' : feasible U' w := by
    intro A
    rw [hroweq]
    exact hfx A
  have hnull' : ∀ z : S → ℚ, (∀ A, tight U' w A →
      rowValue z (profile U' A) = 0) → z = 0 := by
    intro z hz
    let zz : ι → ℚ := fun i => if h : i ∈ S then z ⟨i, h⟩ else 0
    have hz0 : ∀ i, x i = 0 → zz i = 0 := by
      intro i hi
      simp [zz, S, hi]
    have hzrow (A : Submodule K V) :
        rowValue zz (profile U A) = rowValue z (profile U' A) := by
      unfold rowValue
      have heq : (∑ i : S, z i * (profile U' A i : ℚ)) =
          ∑ i : S, zz i.val * (profile U A i.val : ℚ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [zz, i.property, U', profile]
      rw [heq, ← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => zz i * (profile U A i : ℚ))]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hi' : i ∉ S := hi
      rw [show zz i = 0 by simp [zz, hi'], zero_mul]
    have hzt (A : Submodule K V) (hAt : tight U x A) :
        rowValue zz (profile U A) = 0 := by
      rw [hzrow]
      apply hz A
      unfold tight at *
      rw [hroweq]
      exact hAt
    have he := hnull zz hz0 hzt
    ext i
    have hh := congrFun he i.val
    simpa [zz, i.property] using hh
  obtain ⟨A, _, htop, ⟨k, rows, hrows, hcols, hann⟩⟩ :=
      rows_all U' w hw hf'
  let M : (S → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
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
    apply hnull' z
    intro C hC
    apply hann z (fun j => congrFun hz j) C (htop C hC) hC
  have hcard : Fintype.card S ≤ k := by
    have hh := LinearMap.finrank_le_finrank_of_injective hM
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hh
  have hcol (i : S) : ∑ j, rows j i ≤ r := by
    rw [hcols]
    unfold profile
    exact (Submodule.finrank_mono inf_le_left).trans (le_of_eq (hrU i.val))
  have hrowsum : (k : ℚ) ≤
      ∑ j : Fin k, ∑ i : S, w i * (rows j i : ℚ) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (f := fun _ => (1 : ℚ)) (g := fun j => rowValue w (rows j))
      (fun j _ => hrows j)
    simpa [rowValue] using hh
  rw [Finset.sum_comm] at hrowsum
  have htotal : (∑ j : S, ∑ i : Fin k, w j * (rows i j : ℚ)) ≤
      (r : ℚ) * ∑ i : S, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum, mul_comm (r : ℚ)]
    apply mul_le_mul_of_nonneg_left _ (hw i).le
    rw [← Nat.cast_sum]
    exact_mod_cast hcol i
  have hm : (Fintype.card S : ℚ) ≤ (r : ℚ) * ∑ i : S, w i :=
    (show (Fintype.card S : ℚ) ≤ k by exact_mod_cast hcard).trans (hrowsum.trans htotal)
  have hc : (∑ i : S, w i)^2 ≤ (Fintype.card S : ℚ) * ∑ i : S, (w i)^2 := by
    have hh : (∑ i : S, ∑ j : S, (2*w i*w j)) ≤
        ∑ i : S, ∑ j : S, ((w i)^2 + (w j)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (w i-w j)]
    have hleft : (∑ i : S, ∑ j : S, (2*w i*w j)) =
        2*(∑ i : S, w i)^2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hright : (∑ i : S, ∑ j : S, ((w i)^2 + (w j)^2)) =
        2*(Fintype.card S : ℚ)*∑ i : S, (w i)^2 := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hleft, hright] at hh
    linarith
  have hs : 0 ≤ ∑ i : S, (w i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc2 := hc.trans (mul_le_mul_of_nonneg_right hm hs)
  have hsum2 : (∑ i : S, w i ^ 2) = ∑ i, x i ^ 2 := by
    simpa [w, pow_two] using hsum x
  rw [hsum', hsum2] at hc2
  by_cases hzero : ∑ i, x i = 0
  · rw [hzero]
    positivity
  · have hp : 0 < ∑ i, x i :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hx i)) (Ne.symm hzero)
    apply (mul_le_mul_iff_right₀ hp).1
    nlinarith only [hc2]

end DotExplore.Packing

end
