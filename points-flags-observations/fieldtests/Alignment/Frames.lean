import Alignment.Area

/-! # Robust transverse choices and their dual functionals -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Alignment
open Paired Pullback
universe u

section Stable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {v u : Fin d → E} {M t ε : ℝ} {x y : E}

def Stable (v : Fin d → E) (M : ℝ) : Prop :=
  ∀ c : Fin d → ℝ, (∑ i, |c i|) ≤ M * ‖∑ i, c i • v i‖

def budget (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | d+1 => 1/t + budget t d * (1+1/t)

lemma budget_pos (ht : 0 < t) (d : ℕ) : 0 < budget t d := by
  induction d with
  | zero => exact one_pos
  | succ d ih => rw [budget]; positivity

lemma Stable.extend (h : Stable v M) (hm : 0 ≤ M) (ht : 0 < t)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hp : t ≤ |inner ℝ x y|)
    (ho : ∀ i, inner ℝ x (v i) = 0) :
    Stable (Fin.cons y v : Fin (d+1) → E) (1/t+M*(1+1/t)) := by
  intro c
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i ↦ c i • _)]
  simp only [Fin.cons_zero,Fin.cons_succ]
  let z := ∑ i : Fin d, c i.succ • v i
  let w := c 0 • y + z
  have hz : inner ℝ x z = 0 := by simp [z,inner_sum,real_inner_smul_right,ho]
  have ha : |c 0| ≤ 1/t * ‖w‖ := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ ht]
    have hh := abs_real_inner_le_norm x w
    rw [hx,one_mul] at hh
    have he : inner ℝ x w = c 0 * inner ℝ x y := by
      rw [show w = c 0 • y + z from rfl,inner_add_right,hz,add_zero,real_inner_smul_right]
    rw [he,abs_mul] at hh
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hh
  have hb : ‖z‖ ≤ (1+1/t)*‖w‖ := by
    have he : w - c 0 • y = z := add_sub_cancel_left _ _
    have hh := norm_sub_le w (c 0 • y)
    rw [he,norm_smul,Real.norm_eq_abs,hy,mul_one] at hh
    rw [add_mul,one_mul]
    exact hh.trans (add_le_add le_rfl ha)
  rw [add_mul,mul_assoc M]
  exact add_le_add ha ((h (fun i ↦ c i.succ)).trans (mul_le_mul_of_nonneg_left hb hm))

end Stable

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {v u : Fin d → E} {M t ε : ℝ} {x y : E}

lemma Stable.perturb (h : Stable v M) (hm : 0 < M) (he : M*ε ≤ 1/2)
    (hp : ∀ i, dist (v i) (u i) ≤ ε) : Stable u (2*M) := by
  intro c
  have hd : ‖(∑ i, c i • v i) - ∑ i, c i • u i‖ ≤ (∑ i, |c i|)*ε := by
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm];exact hp i) (abs_nonneg _)
  let a := ∑ i, |c i|
  have hn : 0 ≤ a := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hu := norm_le_norm_sub_add (∑ i, c i • v i) (∑ i, c i • u i)
  have ha : a ≤ M*(a*ε + ‖∑ i, c i • u i‖) :=
    (h c).trans (mul_le_mul_of_nonneg_left (hu.trans (add_le_add hd le_rfl)) hm.le)
  change a ≤ _
  linarith [mul_le_mul_of_nonneg_right he hn]

lemma Stable.coeff (h : Stable v M) (c : Fin d → ℝ) (i : Fin d) :
    |c i| ≤ M * ‖Fintype.linearCombination ℝ v c‖ :=
  (Finset.single_le_sum (f := fun j ↦ |c j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans (h c)

lemma Stable.bijective [FiniteDimensional ℝ E] (h : Stable v M)
    (hd : Module.finrank ℝ E = d) : Function.Bijective (Fintype.linearCombination ℝ v) := by
  have he : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_pi,Fintype.card_fin,hd]
  have hi : Function.Injective (Fintype.linearCombination ℝ v) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hc
    ext i
    have hh := h.coeff c i
    simpa [hc] using hh
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

theorem Stable.dual [FiniteDimensional ℝ E] (h : Stable v M) (hd : Module.finrank ℝ E = d) :
    ∃ F : Fin d → (E →ₗ[ℝ] ℝ), (∀ i y, |F i y| ≤ M * ‖y‖) ∧
      ∀ i j, F i (v j) = if i = j then 1 else 0 := by
  let e := LinearEquiv.ofBijective _ (h.bijective hd)
  refine ⟨fun i ↦ (LinearMap.proj i).comp e.symm.toLinearMap,?_,?_⟩
  · intro i y
    change |e.symm y i| ≤ _
    have hh : |e.symm y i| ≤ M*‖e (e.symm y)‖ := h.coeff (e.symm y) i
    rwa [e.apply_symm_apply] at hh
  · intro i j
    let c : Fin d → ℝ := fun l ↦ if l = j then 1 else 0
    have he : e c = v j := by
      change (∑ l, c l • v l) = _
      simp [c,ite_smul]
    change e.symm (v j) i = _
    rw [← he,e.symm_apply_apply]

end Coordinates

section Centres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {v u : Fin d → E} {M t ε : ℝ} {x y : E}
    [FiniteDimensional ℝ E] {P : E → Prop}

open Submodule
open scoped InnerProductSpace

lemma normal_choice (v : Fin d → E) (hd : d < Module.finrank ℝ E) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ i, inner ℝ x (v i) = 0 := by
  let S := span ℝ (Set.range v)
  have hs : S ≠ ⊤ := by
    have hm : Module.finrank ℝ S ≤ d := by
      apply (finrank_span_le_card (Set.range v)).trans
      rw [Set.toFinset_card]
      exact (Fintype.card_range_le _).trans_eq (Fintype.card_fin _)
    intro he
    rw [he,finrank_top] at hm
    exact hd.not_ge hm
  have hn : Sᗮ ≠ ⊥ := fun e ↦ hs (orthogonal_eq_bot_iff.mp e)
  obtain ⟨x,hx,h₀⟩ := exists_mem_ne_zero_of_ne_bot hn
  refine ⟨axis x,axis_unit h₀,fun i ↦ ?_⟩
  have he := (mem_orthogonal' S x).mp hx (v i) (subset_span (Set.mem_range_self i))
  rw [axis,real_inner_smul_left,he,mul_zero]

lemma choose_centres (hp : ∀ x : E, ‖x‖ = 1 →
    ∃ y, P y ∧ ‖y‖ = 1 ∧ t ≤ |inner ℝ x y|) (ht : 0 < t)
    (hd : d ≤ Module.finrank ℝ E) :
    ∃ v : Fin d → E, Stable v (budget t d) ∧ ∀ i, P (v i) := by
  induction d with
  | zero =>
    refine ⟨Fin.elim0,?_,fun i ↦ Fin.elim0 i⟩
    intro c
    simp
  | succ d ih =>
    obtain ⟨v,hv,hh⟩ := ih (Nat.le_of_succ_le hd)
    obtain ⟨x,hx,ho⟩ := normal_choice v hd
    obtain ⟨y,hy,hn,hp'⟩ := hp x hx
    refine ⟨Fin.cons y v,hv.extend (budget_pos ht d).le ht hx hn hp' ho,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hy
    | succ j => simpa using hh j

end Centres

end Alignment
end
