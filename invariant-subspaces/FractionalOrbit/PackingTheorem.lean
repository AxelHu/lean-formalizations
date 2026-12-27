module
public import FractionalOrbit.PackingCount
public import FractionalOrbit.PackingBest

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι]

/-- The fractional packing bound holds for all rational feasible weights,
all fields, and all t-intersecting families of r-dimensional subspaces. -/
theorem fractional_intersecting (U : ι → Submodule K V) (r t : ℕ)
    (ht : 0 < t) (htr : t ≤ r)
    (hrU : ∀ i, finrank K (U i) = r)
    (hinter : ∀ i j, t ≤ finrank K (U i ⊓ U j : Submodule K V))
    (x0 : ι → ℚ) (hx0 : ∀ i, 0 ≤ x0 i) (hf0 : feasible U x0) :
    ∑ i, x0 i ≤ ((r : ℚ) - 1) / (t : ℚ) + 1 / (r : ℚ) := by
  classical
  have hr : 0 < r := by omega
  have hboundnonneg : 0 ≤ ((r : ℚ) - 1) / (t : ℚ) + 1 / (r : ℚ) := by
    have h : (1 : ℚ) ≤ r := by exact_mod_cast hr
    exact add_nonneg (div_nonneg (sub_nonneg.mpr h) (by positivity)) (by positivity)
  by_cases hs0 : (∑ i, x0 i) ≤ 0
  · exact hs0.trans hboundnonneg
  have hI : ∀ i, 0 < finrank K (U i) := by intro i; rw [hrU]; exact hr
  obtain ⟨x, hx, hfx, hge, hnull⟩ := select_best_packing U x0 hI hx0 hf0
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
  have hS : S.Nonempty := by
    by_contra! hn
    have he : S = ∅ := hn
    have hh : ∑ i, x i = 0 := by
      rw [← hsum']
      rw [← Finset.sum_subtype S (fun _ => Iff.rfl) x]
      rw [he]
      simp
    linarith
  let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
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
  obtain ⟨i, _, hlarge⟩ := exists_large_weight
      (Finset.univ : Finset S) (Finset.univ : Finset (Fin k)) rows w r
      Finset.univ_nonempty (by simpa using hcard) hr
      (fun j _ => hrows j) (fun i _ => hcol i)
  let b : S → S → ℕ := fun i j => profile U' (U' i) j
  have hmass := t_mass_bound (Finset.univ : Finset S) b w r t ht htr
      (fun i _ => (hw i).le)
      (fun i _ j _ => hinter j.val i.val)
      (fun i _ => by
        change finrank K (U i.val ⊓ U i.val : Submodule K V) = r
        rw [show U i.val ⊓ U i.val = U i.val from inf_idem _, hrU])
      (fun i _ => by
        have hh := hf' (U' i)
        change rowValue w (profile U' (U' i)) ≤ (finrank K (U i.val) : ℚ) at hh
        rw [hrU] at hh
        exact hh)
      ⟨i, Finset.mem_univ _, hlarge⟩
  rw [hsum'] at hmass
  exact hge.trans hmass

end DotExplore.Packing

end
