import Likelihood

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Fibre
open Real
variable {ι Ω α : Type*} {s : Finset ι} {G : Finset Ω}
  {p q : ι → ℝ} {C ε : ℝ}

def Compares (s : Finset ι) (p q : ι → ℝ) (C ε : ℝ) :=
  ∀ A ⊆ s, mass p A ≤ C * mass q A + ε

theorem adjacent {a b : Ω → ℝ} {K : Ω → ι → ℝ}
    (hC : 0 ≤ C) (pos : ∀ x ∈ G, ∀ i, 0 ≤ K x i)
    (ratio : ∀ x ∈ G, a x ≤ C * b x)
    (hp : Tail s p (atom G a K) ε)
    (hq : Tail s q (atom G b K) ε) :
    Compares s p q C ((1+C) * ε) := by
  intro A hA
  have h := positive_kernel pos ratio A
  have e₁ := (abs_le.mp (event_bound hp hA)).2
  have e₂ := (abs_le.mp (event_bound hq hA)).1
  linarith [mul_le_mul_of_nonneg_left e₂ hC]

theorem adjacent_product {d : Finset α} {a b : α → Ω → ℝ}
    {K : Ω → ι → ℝ} {t : ℝ}
    (pos : ∀ x ∈ G, ∀ i, 0 ≤ K x i)
    (pa : ∀ x ∈ G, ∀ j ∈ d, 0 ≤ a j x)
    (ratio : ∀ x ∈ G, ∀ j ∈ d, a j x ≤ exp t * b j x)
    (hp : Tail s p (atom G (prodWeight d a) K) ε)
    (hq : Tail s q (atom G (prodWeight d b) K) ε) :
    Compares s p q (exp (d.card * t)) ((1+exp (d.card * t)) * ε) :=
  adjacent (exp_pos _).le pos (fun x hx => path_bound d (pa x hx) (ratio x hx)) hp hq

/-- Compare failure probabilities on the same finite alphabet of words.
The event may depend on both laws. Normalization only needs a lower
bound on the current density; no division by an uncontrolled number. -/
theorem bad_set (h : Compares s p q C ε) {A E : Finset ι} {t z δ : ℝ}
    (hA : A ⊆ E) (hE : E ⊆ s)
    (pos : ∀ i ∈ s, 0 ≤ p i) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hs : mass q E ≤ t) (ht : 0 ≤ t) (hd : 0 < δ) (hz : δ ≤ z) :
    mass p A / z ≤ (C * t + ε) / δ := by
  have hb : mass p A ≤ mass p E :=
    sum_le_sum_of_subset_of_nonneg hA (fun i hi _ => pos i (hE hi))
  apply div_le_div₀ (by positivity) _ hd hz
  exact hb.trans ((h E hE).trans (add_le_add (mul_le_mul_of_nonneg_left hs hC) le_rfl))

end Fibre
end FlagRecovery.Records
