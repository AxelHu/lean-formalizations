module
public import CantorModuli.Pivots

/-!
# Rank error is exactly the number of lost leaves

Test the leaf flattening on a vector of coefficients. Its values are
functions of the independent observation covectors, over any field.
An arbitrary subspace of the kernel can be decoded on its pivot set
by a single change at the last site and a single change of decoder.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset Module

variable {K : Type*} [Field K] {S T : Forest} {i : ℕ}

def Hits (s : Finset (T.vertex (i+1))) (F : Maps S T K)
    (D : T.vertex (i+1) → S.vertex (i+1) → K) : Prop :=
  ∀ v ∈ s, ∀ x : T.Covectors K, T.evaluate x (i+1) v =
    ∑ w, D v w * S.evaluate (pull F x) (i+1) w

noncomputable def errorMap (F : Maps S T K)
    (D : T.vertex (i+1) → S.vertex (i+1) → K) :
    (T.vertex (i+1) → K) →ₗ[K] (T.Covectors K → K) where
  toFun v x := ∑ u, v u * (T.evaluate x (i+1) u -
    ∑ w, D u w * S.evaluate (pull F x) (i+1) w)
  map_add' a b := by ext x; simp [add_mul, sum_add_distrib]
  map_smul' c a := by ext x; simp [mul_sum,mul_assoc]

noncomputable def loss (F : Maps S T K)
    (D : T.vertex (i+1) → S.vertex (i+1) → K) :=
  finrank K (errorMap F D).range

theorem loss_nullity (F : Maps S T K) (D : T.vertex (i+1) → S.vertex (i+1) → K) :
    loss F D + finrank K (errorMap F D).ker = Fintype.card (T.vertex (i+1)) := by
  simpa only [finrank_pi,loss] using (errorMap F D).finrank_range_add_finrank_ker

theorem Hits.card_le {s : Finset (T.vertex (i+1))} {F : Maps S T K}
    {D : T.vertex (i+1) → S.vertex (i+1) → K} (h : Hits s F D) :
    s.card + loss F D ≤ Fintype.card (T.vertex (i+1)) := by
  rw [add_comm,← loss_nullity F D]
  apply Nat.add_le_add_left
  apply supported
  intro a ha
  apply LinearMap.mem_ker.mpr
  ext x
  change ∑ u, a u * (_ - _) = (0 : K)
  apply sum_eq_zero
  intro u _
  by_cases he : u ∈ s
  · rw [h u he x,sub_self,mul_zero]
  rw [ha u he,zero_mul]

noncomputable def mask (s : Finset (T.vertex (i+1))) :
    ∀ j, (T.vertex (j+1) → K) →ₗ[K] (T.vertex (j+1) → K) :=
  Function.update (fun _ => LinearMap.id) i
    { toFun := fun v u => if u ∈ s then v u else 0
      map_add' := by intro u v; ext j; by_cases hj : j ∈ s <;> simp [hj]
      map_smul' := by intro a v; ext j; by_cases hj : j ∈ s <;> simp [hj] }

theorem mask_eval (s : Finset (T.vertex (i+1))) (x : T.Covectors K) (v : T.vertex (i+1)) :
    T.evaluate (fun j => mask s j (x j)) (i+1) v =
      if v ∈ s then T.evaluate x (i+1) v else 0 := by
  have he : ∀ j < i, mask s j (x j) = x j := by
    intro j hj
    simp [mask,Function.update_of_ne hj.ne]
  simp only [Forest.evaluate,T.evaluate_congr he]
  simp [mask,mul_ite]

/-- A small-rank error on the full tensor yields a uniform decoder
for a corresponding number of individual leaves. -/
theorem extract (F : Maps S T K) (D : T.vertex (i+1) → S.vertex (i+1) → K) :
    ∃ (s : Finset (T.vertex (i+1))) (G : Maps S T K)
        (E : T.vertex (i+1) → S.vertex (i+1) → K),
      Hits s G E ∧ s.card + loss F D = Fintype.card (T.vertex (i+1)) := by
  obtain ⟨s,hs,hv⟩ := pivots (errorMap F D).ker
  have pu : ∀ v : ↥s, ∃ u ∈ (errorMap F D).ker,
      u v = 1 ∧ ∀ w ∈ s, w ≠ v.val → u w = 0 := fun v => hv v v.property
  choose u hu using pu
  let G : Maps S T K := fun j v => (F j v).comp (mask s j)
  let E (v : T.vertex (i+1)) (w : S.vertex (i+1)) :=
    if h : v ∈ s then ∑ a, u ⟨v,h⟩ a * D a w else 0
  have hit : Hits s G E := by
    intro v h x
    let a : ↥s := ⟨v,h⟩
    let y : T.Covectors K := fun j => mask s j (x j)
    have hn := congrFun (LinearMap.mem_ker.mp (hu a).1) y
    change ∑ w, u a w * (T.evaluate y (i+1) w -
      ∑ z, D w z * S.evaluate (pull F y) (i+1) z) = 0 at hn
    simp only [mul_sub,sum_sub_distrib,sub_eq_zero] at hn
    have hleft : ∑ w, u a w * T.evaluate y (i+1) w = T.evaluate x (i+1) v := by
      rw [sum_eq_single v]
      · rw [show u a v = 1 from (hu a).2.1,one_mul,mask_eval,ite_eq_left h]
      · intro w _ hw
        by_cases hws : w ∈ s
        · rw [(hu a).2.2 w hws hw,zero_mul]
        rw [mask_eval,ite_eq_right hws,mul_zero]
      intro hv'
      exact False.elim (hv' (mem_univ _))
    rw [← hleft,hn]
    simp only [E,dite_eq_left h,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
    rfl
  refine ⟨s,G,E,hit,le_antisymm ?_ ?_⟩
  · have hz := loss_nullity F D
    have hker : s.card ≤ finrank K (errorMap F D).ker := by
      let p : (errorMap F D).ker →ₗ[K] (↥s → K) :=
        { toFun := fun b j => b.val j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have surj : Function.Surjective p := by
        intro b
        refine ⟨∑ j, b j • (⟨u j,(hu j).1⟩ : (errorMap F D).ker),?_⟩
        ext w
        rw [map_sum, Finset.sum_apply,sum_eq_single w]
        · simp only [map_smul,Pi.smul_apply,smul_eq_mul]
          change b w * u w w = _
          rw [(hu w).2.1,mul_one]
        · intro j _ hj
          simp only [map_smul,Pi.smul_apply,smul_eq_mul]
          change b j * u j w = _
          rw [(hu j).2.2 w w.property (fun hh => hj (Subtype.ext hh.symm)),mul_zero]
        intro hn
        exact False.elim (hn (mem_univ _))
      simpa only [finrank_pi,Fintype.card_coe] using
        LinearMap.finrank_le_finrank_of_surjective surj
    omega
  have hz := loss_nullity F D
  omega

end CantorModuli.Tree
