module
public import TriplePrice.DegreeArrows
public import TriplePrice.DecreasingPairing
public import TriplePrice.AdelicMap

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


open Corner
variable {V : Type*} [Fintype V]

/-- The routine local data for an identity in every sorted common rational
basis. Additional places may depend on that basis. At those places the
relative list vanishes, but the two lists of vector heights need not vanish. -/
def Recorded (D E : Degree K W) (w : V → ℝ) (s : V → Fin (finrank K W) → ℝ) :=
  ∀ (B : Basis (Fin (finrank K W)) K W) (a b : Fin (finrank K W) → ℝ),
    D.steps.Splits B a → E.steps.Splits B b → Monotone (fun j => b j - a j) →
    ∃ (n : ℕ) (u : Fin n → ℝ) (R : V ⊕ Fin n → Type)
      (_ : ∀ v, Field (R v)) (L : ∀ v, Local (R v) a b),
      (∀ i, 0 ≤ u i) ∧ (∀ v, (L (.inl v)).s = s v) ∧
      (∀ i, (L (.inr i)).s = 0) ∧
      Volumes (D.quotient LinearMap.id) B a b (mean (Sum.elim w u) (fun v => (L v).f)) ∧
      Volumes (E.induced LinearMap.id) B b a (mean (Sum.elim w u) (fun v => (L v).g))

theorem bond (D E : Degree K W) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (s : V → Fin (finrank K W) → ℝ) (h : Recorded D E w s)
    (q : Fin (finrank K W) → ℝ) (hq : Antitone q) (hn : ∀ j, 0 ≤ q j) :
    ∃ (B : Basis (Fin (finrank K W)) K W) (a b : Fin (finrank K W) → ℝ),
      D.steps.Splits B a ∧ E.steps.Splits B b ∧ Monotone (fun j => b j - a j) ∧
      ∑ v, w v * (∑ j, q j * s v j) ≤ ∑ j, q j * (b j - a j) := by
  obtain ⟨B,a,b,ha,hb,hm,ht⟩ := comparison D E
    (LinearMap.id : W →ₗ[K] W) (fun x => ⟨x,rfl⟩)
    (LinearMap.id : W →ₗ[K] W) (fun _ _ hx => hx)
  have h₁ : D.steps.Splits B a := by
    simpa only [Steps.Splits, Degree.steps, Degree.projection, Submodule.map_id] using ha
  have h₂ : E.steps.Splits B b := by
    simpa only [Steps.Splits, Degree.steps, Degree.intersection, Submodule.comap_id] using hb
  obtain ⟨n,u,R,hR,L,hu,hL,h₀,hf,hg⟩ := h B a b h₁ h₂ hm
  refine ⟨B,a,b,h₁,h₂,hm,?_⟩
  rw [← mean_pair]
  have hwu (v) : 0 ≤ Sum.elim w u v := by
    cases v with
    | inl v => exact hw v
    | inr j => exact hu j
  have he : mean (Sum.elim w u) (fun v => (L v).s) = mean w s := by
    funext j
    simp [mean, Fintype.sum_sum_type, hL, h₀]
  have hpre := ht (Sum.elim w u) hwu L hf hg
  rw [he] at hpre
  exact pair_le _ _ hpre q hq hn

end TriplePrice.Flags
