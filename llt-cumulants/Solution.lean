module
public import CommutingLifts.CumulantsMacdonaldCumulant
public import CommutingLifts.CumulantsLLTCumulant

@[expose] public section
noncomputable section
namespace CumulantTheorems
open CommutingLifts.Cumulants ColorTable Alternant Restrictions Polynomial Finset
open scoped Classical
attribute [local instance] ChainWeight.partType

section LLT
variable {T V C : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
  [Fintype V] [Fintype C] [Fintype T] {s n : ℕ}
  (g : Grid V C T) (color : T → Clr s) (b : Pairs T → ℕ)

/-- Count attacks in strict decrease on the block, subtracting one shift per pair. -/
def shiftedBlock {p : T → Prop} (w : g.Region p → Fin n) : ℤ[X] :=
  if g.legal w then
    X ^ (∑ t : Pairs (Subtype p), (g.localInv w t - b (Blocks.forget t)))
  else 0

/-- The LLT polynomial of the components selected by p. -/
def lltBlock (p : T → Prop) (n : ℕ) : MvPolynomial (Fin n) ℤ[X] :=
  Alternant.enumerate (fun w : g.Region p → Fin n => shiftedBlock g b w)

/-- The Möbius sum of products of the shifted LLT polynomials on the blocks. -/
def lltNumerator (n : ℕ) : MvPolynomial (Fin n) ℤ[X] :=
  ∑ π : Part s, Series.mu π • ∏ j : Quotient π,
    lltBlock g b (fun t => Blocks.block color π t = j) n

/-- Every pair shift is bounded by the corresponding inversion count for
every legal filling. This allows both zero and minimum-inversion shifts. -/
theorem shifted_llt
    (legal : ∀ t, ∀ w : V → ℕ, g.Valid w → b t ≤ g.attacks w t)
    (n : ℕ) :
    ∃ F : MvPolynomial (Fin n) ℤ[X],
      lltNumerator g color b n = MvPolynomial.C ((X - 1)^s : ℤ[X]) * F ∧
      Symmetric F ∧
      ∀ a : Fin n → ℕ, Antitone a →
        ∃ p : ℕ[X], schurCoeff a F = p.map (Nat.castRingHom ℤ) := by
  have adm : ∀ t, b t ≤ g.minimum t := by
    intro t
    obtain ⟨w, hw, he⟩ := (g.true_minimum t).1
    rw [← he]
    exact legal t w hw
  let D : g.Setting s := ⟨color, b, adm⟩
  obtain ⟨_, _, _, h⟩ := D.llt_cumulant ℚ
  obtain ⟨F, eqn, symm, _, _, pos, _⟩ := h n
  refine ⟨F, ?_, symm, fun a ha => ?_⟩
  · have raw : lltNumerator g color b n = D.rawLLT n := by rfl
    exact raw.trans eqn
  obtain ⟨p, hp, _⟩ := pos a ha
  exact ⟨p, hp⟩

end LLT

/-- The inputs are weakly decreasing row lengths. Each block uses their
componentwise sum. The modified Macdonald polynomial uses the ordinary
Haglund–Haiman–Loehr filling formula, with q inside and t outside. -/
theorem hhl_macdonald {s H : ℕ} (A : Input.Rows s H) (n : ℕ) :
    ∃ F : MvPolynomial (Fin n) Ribbon.QT,
      A.raw n = MvPolynomial.C (C ((X - 1)^s : ℤ[X])) * F ∧
      Symmetric F ∧
      ∀ a : Fin n → ℕ, Antitone a →
        ∃ p : Polynomial ℕ[X], schurCoeff a F = Ribbon.liftQT p := by
  obtain ⟨F, eqn, symm, pos, _⟩ := A.macdonald_cumulant n
  exact ⟨F, eqn, symm, pos⟩

end CumulantTheorems
end
end
