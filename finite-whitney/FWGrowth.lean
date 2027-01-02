import FWFekete
import FWLagrange
import FWDenominator

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Real Polynomial

/-- Uniform in all derivative orders on the full closed one-neighborhood
common to the nodes, after fixing a scale with diameter at most 1/e.
Only the product inequalities enter, without any local cardinality bound. -/
theorem derivative_growth {A : Set ℝ} (hc : IsCompact A) (hi : A.Infinite)
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ exp (-1)) (h : ProductTests A)
    {g : ℝ} (hg : 1 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ n →
      ∀ P : ℝ[X], P.natDegree ≤ n → (∀ z ∈ A, |P.eval z| ≤ 1) →
      ∀ x : ℝ, (∀ z ∈ A, dist x z ≤ 1) →
        |(derivative^[k] P).eval x| ≤ k.factorial *
          ((n+1 : ℝ) * (exp (C*(n:ℝ)^g) * (n.choose k : ℝ))) := by
  obtain ⟨C,hC,hur⟩ := denominator.{0,0} hg hd h
  refine ⟨C,hC,?_⟩
  intro n hn k hk P hP hy x hx
  obtain ⟨v,hv,hinj,hm⟩ := fekete hc hi (n+1)
  apply lagrange_derivatives hk P hP v hinj _ (fun i => hy _ (hv i)) (fun i => hx _ (hv i))
  intro i
  let s := (univ : Finset (Fin (n+1))).erase i
  have hs : s.card = n := by simp [s]
  haveI : Nonempty s := (card_pos.mp (show 0 < s.card by omega)).to_subtype
  obtain ⟨y,hy',hyv⟩ := hur s (fun j => v j.val) (fun j => hv j.val)
  rw [Fintype.card_coe,hs,univ_eq_attach,prod_attach s (fun j => dist y (v j))] at hyv
  exact hyv.le.trans (hm i y hy')

theorem markov_growth {A : Set ℝ} (hc : IsCompact A) (hi : A.Infinite)
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ exp (-1)) (h : ProductTests A)
    {g : ℝ} (hg : 1 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ P : ℝ[X], P.natDegree ≤ n → (∀ z ∈ A, |P.eval z| ≤ 1) →
      ∀ x ∈ A, |P.derivative.eval x| ≤ (n+1 : ℝ) * (exp (C*(n:ℝ)^g) * n) := by
  obtain ⟨C,hC,hs⟩ := derivative_growth hc hi hd h hg
  refine ⟨C,hC,?_⟩
  intro n hn P hP hy x hx
  simpa using hs n hn 1 hn P hP hy x (fun z hz =>
    (hd x hx z hz).trans (Real.exp_le_one_iff.mpr (by norm_num)))

end FiniteWhitney
