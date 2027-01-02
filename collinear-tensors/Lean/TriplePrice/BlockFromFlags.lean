module
public import TriplePrice.IndependentCuts
public import TriplePrice.Prescribed

/-!
# Inputs from one ungraded block

The finite trial values r may approach their optima without attaining them.
The only price inequalities here are single-place dual tests, at the given
admissible geometric tuple. No global comparison is an input.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Flags Finset Module

variable {K T V : Type*} [Field K] [Fintype T] [Fintype V]

def Inputs (K : Type*) [Field K] (D H : ℝ) (P : V → ℝ) (t : V → Scale)
    (l : T → ℝ) (w : V → ℝ) (σ : T → ℝ) :=
  ∃ (k x y : ℕ) (n : Fin (k+1) → ℕ),
    let W := fun i => Fin (n i) → K
    ∃ (G : Diagram K (Fin x → K) (Fin y → K) W)
      (a : Fin (k+1) → ℝ) (q : ∀ i, Fin (finrank K (W i)) → ℝ)
      (z : ∀ i, T → Fin (finrank K (W i)) → ℝ) (r : V → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = D ∧
      (∀ i, Antitone (q i)) ∧ (∀ i j, 0 ≤ q i j) ∧ (∀ i, ∑ j, q i j = 1) ∧
      G.Admits q ∧ (∑ i, a i * entropy (q i)) = H ∧
      (∀ i τ, ∑ j, spectrum (l τ) (z i τ) j = 1) ∧
      (∀ v, H - (t v).val * r v ≤ P v) ∧ G.Realizes w σ r q z

theorem compare_block {D H : ℝ} {P : V → ℝ} {t : V → Scale}
    {l : T → ℝ} {w : V → ℝ} {σ : T → ℝ}
    (hD : 0 < D) (hw : ∀ v, 0 ≤ w v) (hσ : ∀ τ, 0 ≤ σ τ)
    (hσ₁ : ∑ τ, σ τ = 1) (h : Inputs K D H P t l w σ) :
    ∑ v, w v / (t v).val * (H - P v) ≤ ∑ τ, σ τ * l τ - H/(2*D) := by
  obtain ⟨k,x,y,n,G,a,q,z,r,ha,ha₁,hm,hn,hq,hadm,hH,hl,hp,he⟩ := h
  have hh := G.half hw hσ hσ₁ hm hn hq hadm he l hl a ha D hD ha₁
  rw [hH] at hh
  refine le_trans (sum_le_sum (fun v _ => ?_)) hh
  rw [div_mul_eq_mul_div, div_le_iff₀ (t v).property]
  have hle : H - P v ≤ (t v).val * r v := by linarith only [hp v]
  linarith only [mul_le_mul_of_nonneg_left hle (hw v)]

end TriplePrice.Mean
