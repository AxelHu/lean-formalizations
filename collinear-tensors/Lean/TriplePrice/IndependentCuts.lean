module
public import TriplePrice.PhysicalEntropy
public import TriplePrice.DiagramTest

@[expose] public section
noncomputable section
namespace TriplePrice.Flags
open Module Submodule Finset

variable {K X Y I : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]


namespace Diagram
variable [FiniteDimensional K X] [FiniteDimensional K Y] [∀ i, FiniteDimensional K (W i)]
    [Fintype I] {V T : Type*} [Fintype V] [Fintype T]
    (G : Diagram K X Y W)

/-- Finite local tests approximating each required local value, together
with an independently chosen physical cut at each infinite place. The
input at infinity is the list of singular heights, with all other bond
lists zero. No rational trial for the aggregate is supplied. -/
def Realizes
    (w : V → ℝ) (σ : T → ℝ) (r : V → ℝ)
    (q : ∀ i, Fin (finrank K (W i)) → ℝ)
    (z : ∀ i, T → Fin (finrank K (W i)) → ℝ) :=
  ∀ (c : T → I) (ε : ℝ), 0 < ε →
    ∃ (U : Degree K X) (Z : Degree K Y) (D E : ∀ i, Degree K (W i))
      (s : ∀ i, V ⊕ T → Fin (finrank K (W i)) → ℝ),
      G.Metric U Z D E ∧
      (∀ i, Recorded (D i) (E i) (Sum.elim w σ) (s i)) ∧
      (∀ v, r v - ε ≤ ∑ i, ∑ j, q i j * s i (.inl v) j) ∧
      (∀ τ, s (c τ) (.inr τ) = z (c τ) τ) ∧
      ∀ τ i, i ≠ c τ → s i (.inr τ) = 0

variable {w : V → ℝ} {σ : T → ℝ}
    {r : V → ℝ} {q : ∀ i, Fin (finrank K (W i)) → ℝ}
    {z : ∀ i, T → Fin (finrank K (W i)) → ℝ}

theorem at_cuts (hw : ∀ v, 0 ≤ w v) (hσ : ∀ τ, 0 ≤ σ τ)
    (hm : ∀ i, Antitone (q i)) (hn : ∀ i j, 0 ≤ q i j)
    (ha : G.Admits q) (h : G.Realizes w σ r q z) (c : T → I) :
    ∑ v, w v * r v +
      ∑ τ, σ τ * (∑ j, q (c τ) j * z (c τ) τ j) ≤ 0 := by
  let M := ∑ v, w v
  have hM : 0 < M + 1 := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => hw _) zero_lt_one
  let A := ∑ v, w v * r v + ∑ τ, σ τ * (∑ j, q (c τ) j * z (c τ) τ j)
  change A ≤ 0
  by_contra! hA
  let ε := A / (M + 1)
  have hε : 0 < ε := div_pos hA hM
  obtain ⟨U,Z,D,E,s,hme,hs,hf,hc,hz⟩ := h c ε hε
  have hw' (v) : 0 ≤ Sum.elim w σ v := by
    cases v with
    | inl v => exact hw v
    | inr t => exact hσ t
  have ht := G.test hme (Sum.elim w σ) hw' s hs q hm hn ha
  rw [Fintype.sum_sum_type] at ht
  have hi (τ) : ∑ i, ∑ j, q i j * s i (.inr τ) j = ∑ j, q (c τ) j * z (c τ) τ j := by
    rw [sum_eq_single (c τ), hc]
    · intro i _ he
      simp [hz τ i he]
    · simp
  simp only [Sum.elim_inl, Sum.elim_inr, hi] at ht
  have hle := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw i))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
  have herr : ε * (M+1) = A := div_mul_cancel₀ _ hM.ne'
  unfold A M at herr
  linarith only [hε, ht, hle, herr]

/-- The physical cut may depend on the embedding. -/
theorem with_divergence (hw : ∀ v, 0 ≤ w v) (hσ : ∀ τ, 0 ≤ σ τ)
    (hm : ∀ i, Antitone (q i)) (hn : ∀ i j, 0 ≤ q i j) (hq : ∀ i, ∑ j, q i j = 1)
    (ha : G.Admits q) (h : G.Realizes w σ r q z)
    (c : T → I) (l : T → ℝ) :
    ∑ v, w v * r v ≤ ∑ τ, σ τ * (l τ -
      (entropy (q (c τ)) + divergence (q (c τ)) (spectrum (l τ) (z (c τ) τ))) / 2) := by
  have ht := G.at_cuts hw hσ hm hn ha h c
  have hi (τ) := physical_identity (hq (c τ)) (l τ) (z (c τ) τ)
  simp only [hi, mul_sub, sum_sub_distrib] at ht ⊢
  linarith only [ht]

theorem half [Nonempty I] (hw : ∀ v, 0 ≤ w v) (hσ : ∀ τ, 0 ≤ σ τ)
    (hσ₁ : ∑ τ, σ τ = 1)
    (hm : ∀ i, Antitone (q i)) (hn : ∀ i j, 0 ≤ q i j) (hq : ∀ i, ∑ j, q i j = 1)
    (ha : G.Admits q) (h : G.Realizes w σ r q z) (l : T → ℝ)
    (hl : ∀ i τ, ∑ j, spectrum (l τ) (z i τ) j = 1)
    (a : I → ℝ) (ha₀ : ∀ i, 0 ≤ a i) (D : ℝ) (hD : 0 < D) (ha₁ : ∑ i, a i = D) :
    ∑ v, w v * r v ≤ ∑ τ, σ τ * l τ - (∑ i, a i * entropy (q i)) / (2 * D) := by
  obtain ⟨i,hi⟩ := choose_cut a (fun i => entropy (q i)) ha₀ D hD ha₁
  have h₀ := G.at_cuts hw hσ hm hn ha h (fun _ => i)
  have h₁ : ∑ τ, σ τ * (entropy (q i)/2 - l τ) ≤
      ∑ τ, σ τ * ∑ j, q i j * z i τ j :=
    sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (cut_bound (hn i) (hq i) (hl i τ)) (hσ τ)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hσ₁, one_mul] at h₁
  linarith only [h₀,h₁,hi]

end Diagram
end TriplePrice.Flags
