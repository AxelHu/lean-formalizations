module
public import RowWindows.Hyperplane

/-!
# Integer costs on an irregular target

Use the signed support theorem of the prefix paper. Each target
coordinate spends one unit in the dimension bound. The remaining
weight, independently at each vertex, is available to the next level.
-/

@[expose] public section
namespace CantorModuli.Tree

open scoped Classical
open Finset Module
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem weighted [Nonempty J] (f : I → (J → K) →ₗ[K] K) (a : I → ℕ) (b : J → ℕ)
    (hb : ∀ j, 0 < b j) (hlt : ∑ i, a i < ∑ j, b j) :
    ∃ x : J → K, x ≠ 0 ∧
      ∑ i with f i x ≠ 0, a i ≤ ∑ j with x j ≠ 0, (b j-1) := by
  let F : I ⊕ J → (J → K) →ₗ[K] K := Sum.elim f LinearMap.proj
  let w : I ⊕ J → ℤ := Sum.elim (fun i => (a i:ℤ)) (fun j => -((b j-1:ℕ):ℤ))
  by_contra! h
  have strict : ∀ x : J → K, x ≠ 0 → 0 < ∑ i : I ⊕ J with F i x ≠ 0, w i := by
    intro x hx
    rw [sum_filter,Fintype.sum_sum_type]
    change 0 < (∑ i, if f i x ≠ 0 then (a i:ℤ) else 0) +
      (∑ j, if x j ≠ 0 then -((b j-1:ℕ):ℤ) else 0)
    rw [← sum_filter,← sum_filter,sum_neg_distrib,← sub_eq_add_neg, sub_pos]
    exact_mod_cast h x hx
  have hw := RowWindows.Compare.support_surplus F w strict
  have proj (j : J) : (LinearMap.proj j : (J → K) →ₗ[K] K) ≠ 0 := by
    intro he
    exact one_ne_zero (DFunLike.congr_fun he (fun _ => (1:K)))
  rw [finrank_pi,sum_filter,Fintype.sum_sum_type] at hw
  change (Fintype.card J:ℤ) ≤ (∑ i, if f i ≠ 0 then (a i:ℤ) else 0) +
    (∑ j, if (LinearMap.proj j : (J → K) →ₗ[K] K) ≠ 0 then -((b j-1:ℕ):ℤ)
            else 0) at hw
  simp only [ite_eq_left (proj _), sum_neg_distrib] at hw
  have hle : (∑ i, if f i ≠ 0 then (a i:ℤ) else 0) ≤ ∑ i, (a i:ℤ) := by
    apply sum_le_sum
    intro i _
    split <;> omega
  have part : ∑ j, (b j:ℤ) = (∑ j, ((b j-1:ℕ):ℤ)) + (Fintype.card J:ℤ) := by
    have he : ∀ j, (b j:ℤ) = ((b j-1:ℕ):ℤ) + 1 := fun j => by have := hb j; omega
    simp_rw [he]
    rw [sum_add_distrib]
    simp
  have ht : ∑ i, (a i:ℤ) < ∑ j, (b j:ℤ) := by exact_mod_cast hlt
  omega

theorem sub_sum {A : Type*} (s : Finset A) (w : A → ℕ)
    (p : A → Prop) [DecidablePred p] :
    (∑ i : s with p i.val, w i.val) = ∑ i ∈ s with p i, w i := by
  rw [sum_filter, sum_filter]
  exact sum_attach s (fun i => if p i then w i else 0)

omit [Fintype I] [Fintype J] in
theorem weighted_active (s : Finset I) (t : Finset J)
    (f : I → (J → K) →ₗ[K] K) (a : I → ℕ) (b : J → ℕ) (hb : ∀ j ∈ t, 0 < b j)
    (hlt : ∑ i ∈ s, a i < ∑ j ∈ t, b j) :
    ∃ x : J → K, (t.filter fun j => x j ≠ 0).Nonempty ∧
      ∑ i ∈ s with f i x ≠ 0, a i ≤ ∑ j ∈ t with x j ≠ 0, (b j-1) := by
  have ht : t.Nonempty := by
    by_contra! e
    simp [e] at hlt
  let : Nonempty ↥t := ht.to_subtype
  let e : (↥t → K) →ₗ[K] (J → K) :=
    { toFun := fun v j => if h : j ∈ t then v ⟨j,h⟩ else 0
      map_add' := by intro u v; ext j; by_cases h : j ∈ t <;> simp [h]
      map_smul' := by intro c v; ext j; by_cases h : j ∈ t <;> simp [h] }
  have hsum : (∑ i : s, a i.val) < ∑ j : t, b j.val := by
    rw [← sum_attach s a,← sum_attach t b] at hlt
    exact hlt
  obtain ⟨v,hv,h⟩ := weighted (fun i : s => (f i).comp e) (fun i => a i.val)
    (fun j : t => b j.val) (fun j => hb j.val j.prop) hsum
  have ext (j : t) : e v j.val = v j := by simp [e]
  refine ⟨e v,?_,?_⟩
  · by_contra! hn
    apply hv
    funext j
    have he : e v j.val = 0 := by
      by_contra hz
      have hmem : j.val ∈ t.filter (fun z => e v z ≠ 0) := mem_filter.mpr ⟨j.prop,hz⟩
      rw [hn] at hmem
      exact notMem_empty _ hmem
    exact (ext j).symm.trans he
  · rw [← sub_sum s,← sub_sum t]
    simpa only [LinearMap.comp_apply,ext] using h

end CantorModuli.Tree
