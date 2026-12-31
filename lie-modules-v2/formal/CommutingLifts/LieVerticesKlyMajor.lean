module

public import CommutingLifts.LieVerticesKlyDescent

/-!
# Rotation of the major-index weight with both endpoint cases
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {n j k : ℕ}


theorem peak_edge {a b : ℕ} (q : K) (ha : 1 ≤ a ∧ a ≤ n)
    (hb : 1 ≤ b ∧ b ≤ n) (hab : a ≠ b) :
    edge q (raiseAt n a) (raiseAt n b) * (if a = n then q else 1) =
      edge q a b * (if b = n then q else 1) := by
  unfold edge raiseAt
  grind

theorem first_product (q : K) (hq : q^n = 1) (hj : j ∈ Icc 1 n) :
    (∏ i ∈ Ico 1 n, if i = j then q^i else 1) = q^j := by
  rw [prod_ite_eq']
  rw [mem_Icc] at hj
  by_cases h : j = n
  · subst j
    simp [hq]
  exact ite_eq_left (mem_Ico.mpr (by omega))

theorem second_product (q : K) (hj : j ∈ Icc 1 n) :
    (∏ i ∈ Ico 1 n, if i+1 = j then q^i else 1) = q^(j-1) := by
  rw [mem_Icc] at hj
  by_cases h : j = 1
  · subst j
    rw [Nat.sub_self,pow_zero]
    apply prod_eq_one
    intro i hi
    rw [mem_Ico] at hi
    exact ite_eq_right (by omega)
  have hm : j-1 ∈ Ico 1 n := mem_Ico.mpr (by omega)
  rw [prod_eq_single_of_mem _ hm]
  · exact ite_eq_left (by omega)
  intro i _ hn
  exact ite_eq_right (by omega)

theorem rotation_identity (hn : 1 ≤ n) (g : Sn n) (q : K) (hq : q^n = 1) :
    let f := weighted n (fun i => q^i) n
    f.coeff ((cycle n n)⁻¹ * g) * q = f.coeff g := by
  let j := atPos g⁻¹ n
  have hj : j ∈ Icc 1 n := pos_mem g⁻¹ (mem_Icc.mpr ⟨hn,le_rfl⟩)
  have he (i : ℕ) : atPos g i = n ↔ i = j := by
    have : atPos g j = n := by rw [show j = atPos g⁻¹ n from rfl,← mul_pos,
      mul_inv_cancel,one_pos]
    exact ⟨fun h => injective_pos g (h.trans this.symm),fun h => h.symm ▸ this⟩
  dsimp only
  apply mul_right_cancel₀ (pow_ne_zero (j-1) (show q ≠ 0 by
    intro h
    rw [h,zero_pow (by omega)] at hq
    exact zero_ne_one hq))
  rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (mem_Icc.mp hj).1,← first_product q hq hj,
    ← second_product q hj,all_edges,all_edges,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  obtain ⟨ha,hb,hab⟩ := neighbours g hi
  rw [rotate_left ⟨hn,le_rfl⟩ g ha.1,rotate_left ⟨hn,le_rfl⟩ g hb.1]
  simpa only [he] using peak_edge (q^i) ha hb hab

end
end CommutingLifts.LieVertices.Kly
