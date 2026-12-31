module

public import CommutingLifts.LieVerticesKlyEdges

/-!
# The Dynkin element is a right eigenvector for arbitrary descent weights
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {n j k : ℕ}


/-- A complete set of adjacent maxima makes the scalar independent of
the order of the edge labels. A missing maximum kills both products. -/
theorem factor_product (q : ℕ → K) (g : Sn n) :
    (∏ k ∈ Ioc 1 n, difference q k g) =
      (∏ i ∈ Ico 1 n, (1 - q i)) * ∏ k ∈ Ioc 1 n, difference 0 k g := by
  by_cases h : (Ico 1 n).image (peak g) = Ioc 1 n
  · have hi := peak_injective g h
    rw [← h,prod_image hi,prod_image hi,← prod_mul_distrib]
    exact prod_congr rfl fun _ hmem => single_factor q g hi hmem
  obtain ⟨k,hk,hmiss⟩ : ∃ k ∈ Ioc 1 n, k ∉ (Ico 1 n).image (peak g) := by
    by_contra! hm
    apply h
    apply Subset.antisymm _ (fun k hk => hm k hk)
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact peak_mem g hi
  rw [prod_eq_zero hk (missing_zero q g hmiss),
    prod_eq_zero hk (missing_zero 0 g hmiss),mul_zero]

/-- The descent weights may be unrelated and may vanish. -/
theorem descent_action (hn : 1 ≤ n) (q : ℕ → K) :
    omegaElement K n * weighted n q n = (∏ i ∈ Ico 1 n, (1 - q i)) • omegaElement K n := by
  ext g
  rw [coeff_product hn,MonoidAlgebra.coeff_smul,smul_apply,smul_eq_mul,
    zero_product hn,factor_product]

theorem identity_peaks (n : ℕ) : (Ico 1 n).image (peak (1 : Sn n)) = Ioc 1 n := by
  ext i
  simp only [mem_image,mem_Ico,mem_Ioc,peak,one_pos]
  constructor
  · rintro ⟨j,hj,h⟩
    omega
  intro hi
  exact ⟨i-1,by omega,by omega⟩

theorem omega_identity (K : Type) [Field K] (hn : 1 ≤ n) :
    (omegaElement K n).coeff 1 = 1 := by
  have h := identity_peaks n
  have hi := peak_injective _ h
  rw [zero_product hn,← h,prod_image hi]
  apply prod_eq_one
  intro i hmem
  rw [single_edge _ _ hi hmem]
  simp [one_pos,edge]

end
end CommutingLifts.LieVertices.Kly
