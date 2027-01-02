module
public import WeightBlocks.JointRounding

/-!
# Selecting a subset of a candidate pool together with top-up counts
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset

variable {C I : Type*} [Fintype C] [Fintype I]

theorem choose_slots {N : ℕ} [Nonempty I] (A : C → I → ℝ)
    (g : I → ℝ) (hA : ∀ i j, 0 ≤ A i j) (hg : ∀ j, 0 ≤ g j)
    (x : C → ℝ) (s : I → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : ∀ j, 0 ≤ s j)
    (hcost : (∑ i, x i) + (∑ j, s j) + (Fintype.card I : ℝ) ≤ N+1) :
    ∃ U : Finset C, ∃ d : I → ℕ, U.card + (∑ j, d j) ≤ N ∧
      ∀ j, (∑ i, x i * A i j) + s j * g j ≤
        (∑ i ∈ U, A i j) + (d j:ℝ) * g j := by
  classical
  let b : C ⊕ I → ℕ := Sum.elim (fun _ => 1) (fun _ => N)
  let y : C ⊕ I → ℝ := Sum.elim x s
  let L : C ⊕ I → I → ℝ := Sum.elim A (fun i j => if i = j then g i else 0)
  have hl (i : C ⊕ I) (j : I) : 0 ≤ L i j := by
    cases i with
    | inl i => exact hA i j
    | inr i =>
      change 0 ≤ if i = j then g i else 0
      split
      · apply hg
      · exact le_rfl
  have hy : Reduce.Inside b y := by
    rintro (i|j)
    · simpa [b,y] using hx i
    refine ⟨hs j,?_⟩
    change s j ≤ (N:ℝ)
    have h₁ : (1:ℝ) ≤ Fintype.card I := by
      exact_mod_cast (Fintype.card_pos (α:=I))
    linarith only [single_le_sum (f:=s) (fun j _ => hs j) (mem_univ j),
      sum_nonneg (s:=univ) (f:=x) (fun i _ => (hx i).1),hcost,h₁]
  obtain ⟨z,hz,hc,ha⟩ := Reduce.round_up (N:=N) L hl hy Fintype.card_pos (by
    rw [Fintype.sum_sum_type]; exact hcost)
  let U : Finset C := {i | z (.inl i) = 1}
  let d (j : I) := z (.inr j)
  have hv (i : C) : z (.inl i) = if i ∈ U then 1 else 0 := by
    have hh : z (.inl i) ≤ 1 := hz _
    simp only [U,mem_filter,mem_univ,true_and]
    split <;> omega
  refine ⟨U,d,?_,fun j => ?_⟩
  · rw [Fintype.sum_sum_type] at hc
    simp only [hv,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_one] at hc
    exact hc
  · specialize ha j
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at ha
    simpa only [y, L, d, Sum.elim_inl, Sum.elim_inr, hv, apply_ite Nat.cast,
      Nat.cast_one, Nat.cast_zero, ite_mul, mul_ite, mul_zero, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_eq_left, sum_ite_mem, univ_inter] using ha

end
end WeightBlocks.Pool
