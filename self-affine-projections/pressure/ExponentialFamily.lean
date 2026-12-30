import MemoryWeights
import NormalizedRenewal

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample Real

variable {C : Type*} [Fintype C]
  {d : ℕ → ℕ} {p : Law C} {c : C}
  {x r a G σ β κ η A : ℝ}
  {ξ : ∀ n, Stream C (d n) → ℕ → ℕ → ℂ}
  {τ : ∀ n, Equiv.Perm (Fin (d n))}

def gain (a : ℝ) := 2 + 8*a/(1-a)
def radius (a η σ β : ℝ) :=
  min (1/2) (min ((exp (η/2)-1)/gain a) (budget η σ β / gain a))

theorem gain_pos (ha : 0 < a) (ha' : a < 1) : 0 < gain a := by
  have h := sub_pos.mpr ha'
  unfold gain
  positivity

theorem radius_pos (ha : 0 < a) (ha' : a < 1)
    (room : Room β G σ κ η) (hb : 64*β ≤ σ) : 0 < radius a η σ β := by
  have hg := gain_pos ha ha'
  have hp := budget_pos room hb
  have hx := sub_pos.mpr (room_bounds room hb).1
  unfold radius
  positivity

theorem rates_small (hx : 0 ≤ x) (hr : 0 < r) (ha : r < a) (ha' : a < 1)
    (h : x ≤ radius a η σ β) :
    (smallRates hx hr ha ha').total ≤ exp (η/2) ∧
    (smallRates hx hr ha ha').prefactor ≤ budget η σ β := by
  have hg := gain_pos (hr.trans ha) ha'
  obtain ⟨_,h₀⟩ := le_min_iff.mp h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h₀
  let L := smallRates hx hr ha ha'
  change L.total ≤ _ ∧ L.prefactor ≤ _
  have eq : L.total = 1+x*gain a := by
    unfold L Rates.total Rates.first smallRates gain
    dsimp only
    ring
  constructor
  · rw [eq]
    linarith [(le_div_iff₀ hg).mp h₁]
  refine le_trans (mul_le_of_le_one_left L.first_nn L.ratio_lt.le) ?_
  refine le_trans ?_ ((le_div_iff₀ hg).mp h₂)
  have h3 : L.H = 1+2*x := rfl
  unfold Rates.total at eq
  linarith

def meanPiece (p : Law C) (ξ : ∀ n, Stream C (d n) → ℕ → ℕ → ℂ) (n k : ℕ) :=
  mean (productLaw (homogeneous p (d n))) (fun y => piece (weights (ξ n) y) (n+1) 0 k)

def ordinary (p : Law C) (ξ : ∀ n, Stream C (d n) → ℕ → ℕ → ℂ) (k : ℕ) :=
  meanPiece p ξ k k

/-- Explicit stationarity assumptions, including compatibility of
    piece means across finite sample sizes. -/
structure Family (p : Law C) (c : C) (x r : ℝ)
    (ξ : ∀ n, Stream C (d n) → ℕ → ℕ → ℂ)
    (τ : ∀ n, Equiv.Perm (Fin (d n))) : Prop where
  memory : ∀ n l j, l+j ≤ n+1 → Memory (productLaw (homogeneous p (d n)))
    (symbols (d n) (l+j) c) x r (ξ n) l j
  shift : ∀ n y i, i < n → ∀ k ≤ i+1, ξ n (y ∘ τ n) i k = ξ n y (i+1) k
  same : ∀ n k, k ≤ n → meanPiece p ξ n k = ordinary p ξ k

namespace Family
variable (h : Family p c x r ξ τ)
include h

theorem law (hx : 0 ≤ x) (hr : 0 < r) (ha : r < a) (ha' : a < 1)
    (hsmall : x ≤ 1/2) (n : ℕ) :
    WindowLaw (homogeneous p (d n)) (smallRates hx hr ha ha') (weights (ξ n)) c (n+1) :=
  fun l j hj => exponentiate hx hsmall hr ha ha' (h.memory n l j hj)

theorem move (n : ℕ) : Shift (weights (ξ n)) n (τ n) :=
  fun y i hi k hk => congrArg Complex.exp (h.shift n y i hi k hk)

theorem series (hx : 0 ≤ x) (hr : 0 < r) (ha : r < a) (ha' : a < 1)
    (hsmall : x ≤ 1/2) :
    PieceSeries p c (smallRates hx hr ha ha') (ordinary p ξ) := by
  intro k
  exact ⟨d k,k+1,weights (ξ k),by omega,h.law hx hr ha ha' hsmall k 0 (k+1) (by omega),rfl⟩

end Family

end Scan

end FlagRecovery.Pressure
