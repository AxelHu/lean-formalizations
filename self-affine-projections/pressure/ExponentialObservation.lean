import IncrementMemory

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample
variable {C : Type*} [Fintype C] {p : Law C} {c : C}
  {x r a G β σ κ η D A δ : ℝ} {d j i s k b n l : ℕ} {f : Sequence C}


/-- Two consecutive lengths live on the same 2(n+1)-letter sample.
    Only the two displayed endpoint tests matter. -/
def Comparison (Y : Type*) [SeminormedAddCommGroup Y] (p : Law C) (c : C)
    (f : Sequence C) (z : ℂ) (β κ η : ℝ) :=
  ∀ (n : ℕ), 8 ≤ n → ∀ (l : ℕ), (l:ℝ) ≤ κ*n →
  ∀ (A D δ : ℝ), 1 ≤ A → D ≤ A * Real.exp (η*n) →
    0 ≤ δ → δ ≤ A * Real.exp (-β*n) →
  ∀ (I : Sample.Stream C (sampleSize n) → ℂ)
    (F : ℕ → Sample.Stream C (sampleSize n) → ℂ)
    (T : (Sample.Stream C (sampleSize n) → ℂ) →+ Y),
    (∀ y, F n (y ∘ cycle n) = F (n+1) y) →
    (∀ j, n ≤ j → j ≤ n+1 → EndsAt I (F j) j l D) →
    (∀ j, n ≤ j → j ≤ n+1 →
      Tests (gap (homogeneous p (sampleSize n)) (n/2) T)
        (symbols (sampleSize n) j c) (3*l+retained κ n) δ) →
    (∀ g, ‖T g‖ ≤ l1 (iid p (sampleSize n)) g) →
    ‖T (observed z I (F (n+1)) (weights (arrange f c n)) (n+1)) -
      T (observed z I (F n) (weights (arrange f c n)) n)‖ ≤
      2 * constant (amp A η) η * Real.exp (-η*n)

open Real

theorem exponential_observation (mem : Increments p x r f) (c : C)
    (room : Room β G σ κ η) (hb : 64*β ≤ σ)
    (hr : 0 < r) (ha : r < a) (ha' : a < 1)
    (hC : (Fintype.card C : ℝ) ≤ exp G) (hsize : 1/a ≤ exp G)
    (hgap : r/a ≤ exp (-σ)) (hx : 0 ≤ x) (hsmall : x ≤ radius a η σ β) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ exp (η/2) ∧
      Series.Root (Series.normalized (ordinary p (arrange f c)) z)
        (exp (η/2)*(smallRates hx hr ha ha').prefactor)
        (exp (η/2)*(smallRates hx hr ha ha').speed) ∧
      ∀ (Y : Type*) [SeminormedAddCommGroup Y], Comparison Y p c f z β κ η := by
  have half := (le_min_iff.mp hsmall).1
  have fam := increment_family mem c
  obtain ⟨total,pref⟩ := rates_small hx hr ha ha' hsmall
  have src := fam.series hx hr ha ha' half
  obtain ⟨z,hz⟩ := prepare src room hb hgap total pref
  refine ⟨z,hz.scalar.nonzero,hz.scalar.bound,hz.scalar.root,?_⟩
  intro Y _ n hn l hl A D δ hA hd hδ hδ' I F T hf h t hT
  exact normalized_renewal hz hn (fam.law hx hr ha ha' half n) (fam.move n)
    (fam.same n) F hf h room hb hl hC hsize hgap total hA hd hδ hδ' t hT

end Scan

end FlagRecovery.Pressure
