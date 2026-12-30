import FlatIncidence.FiniteReading

/-! The finite coupling-to-mass bound, with the conditioning cost left explicit. -/

noncomputable section

namespace FlatIncidence

namespace Bin

variable {Ω P Z L : Type*} [Fintype Ω] [Fintype P] [Fintype Z] [Fintype L]
    [Nonempty Ω] [Nonempty L] [DecidableEq P] [DecidableEq Z] [DecidableEq L]

/-- The finite translation test with a bounded decoding list. The transverse
label and the observation may both contain the same conditioning data. -/
theorem motion_cost (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (hn : ∑ x, w x = 1)
    (p q : Ω → P) (i j : Ω → ℤ) (z : Ω → Z) (l : Ω → L)
    (same : ∀ f : P → ℤ → ℝ,
      ∑ x, w x * f (p x) (i x) = ∑ x, w x * f (q x) (j x))
    (decode : ∀ x y, z x = z y → l x = l y → p x = p y ∧ i x = i y)
    {r : ℝ} (hr : 0 < r) (bad : ∑ x, w x * miss (p x) (i x) (q x) (j x) ≤ r) :
    label w p - Real.log r ≤ label w z + Real.log (Fintype.card L) := by
  have h₁ := conditional w p i hw hn q j same hr bad
  have h₂ := coarsen w hw (fun x => (p x, i x)) (fun x => (z x, l x))
    (fun x y h => Prod.ext (decode x y (congrArg Prod.fst h) (congrArg Prod.snd h)).1
      (decode x y (congrArg Prod.fst h) (congrArg Prod.snd h)).2)
  rw [pair_chain w hw p i] at h₂
  have h₃ := list_cost w hw hn z l
  linarith

/-- Finite-resolution exclusion of a retained mass θ. Entropies, the scale K
and losses are in nats. The lower bound on the complement is unnormalized. -/
theorem motion_mass (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (hn : ∑ x, w x = 1)
    (p q : Ω → P) (i j : Ω → ℤ) (z : Ω → Z) (l : Ω → L)
    (same : ∀ f : P → ℤ → ℝ,
      ∑ x, w x * f (p x) (i x) = ∑ x, w x * f (q x) (j x))
    (decode : ∀ x y, z x = z y → l x = l y → p x = p y ∧ i x = i y)
    {r K t δ θ A e common other : ℝ}
    (hr : 0 < r) (bad : ∑ x, w x * miss (p x) (i x) (q x) (j x) ≤ r)
    (decay : Real.log r ≤ A - K)
    (nonneg : 0 ≤ θ)
    (transverse : (t - 1 + δ) * K - e ≤ label w p - common)
    (rest : (1 - θ) * (t * K) - e ≤ other)
    (budget : θ * (label w z - common) + other ≤ t * K + e) :
    θ * (δ * K - e - A - Real.log (Fintype.card L)) ≤ 2 * e := by
  have cost := motion_cost w hw hn p q i j z l same decode hr bad
  have taken : t * K + (δ * K - e - A - Real.log (Fintype.card L)) ≤
      label w z - common := by linarith
  have paid := mul_le_mul_of_nonneg_left taken nonneg
  linarith

/-- A convenient form when all lower order terms fit into half the transverse gap. -/
theorem mass_le {θ δ K e a : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ) (hK : 0 < K)
    (h : θ * (δ * K - e - a) ≤ 2 * e) (lower : e + a ≤ δ * K / 2) :
    θ ≤ 4 * e / (δ * K) := by
  rw [le_div_iff₀ (mul_pos hδ hK)]
  have paid := mul_le_mul_of_nonneg_left lower hθ
  linarith

end Bin

end FlatIncidence
