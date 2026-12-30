import Delocalization

/-! Conditional small balls with an offset selected at the initial time. -/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {a V L R : ℝ}

namespace Walk
variable (p : Walk μ X a V L)
include p

def restart (i : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S)
    {Z : Ω → ℝ} (hz : Measurable[p.past i] Z) :
    Walk (μ.restrict S) (fun k => X (i+k)-Z) a V L := by
  let Y := fun k => X (i+k)-Z
  have e : ∀ k, diff Y k 1 = diff X (i+k) 1 := by
    intro k
    ext x
    simp only [Y, diff, Pi.sub_apply, Nat.add_assoc]
    ring
  have seen : ∀ k : ℕ, MeasurableSet[p.past (i+k)] S :=
    fun k => p.mono (Nat.le_add_right i k) S hs
  refine { past := fun k => p.past (i+k)
           sub := fun k => p.sub _
           mono := fun _ _ h => p.mono (Nat.add_le_add_left h _)
           seen := fun k => (p.seen _).sub
             (hz.mono (p.mono (Nat.le_add_right i k)) le_rfl)
           first := ?_
           square := ?_
           mart := ?_
           low := ?_
           high := ?_ }
  · intro k
    rw [e k]
    exact (p.first _).integrableOn
  · intro k
    rw [e k]
    exact (p.square _).integrableOn
  · intro k
    rw [e k]
    exact (condExp_restrict_ae_eq_restrict (p.sub _) (seen k) (p.first _)).trans
      (ae_restrict_of_ae (p.mart _))
  · intro k
    rw [e k]
    filter_upwards [condExp_restrict_ae_eq_restrict (p.sub _) (seen k) (p.capped _),
      ae_restrict_of_ae (p.low (i+k))] with x eq g
    exact g.trans eq.ge
  · intro k
    rw [e k]
    filter_upwards [condExp_restrict_ae_eq_restrict (p.sub _) (seen k) (p.square _),
      ae_restrict_of_ae (p.high (i+k))] with x eq g
    exact eq.le.trans g

/-- The centre Z and the event S are both allowed to use the entire
prefix of length i. There is no condition on the size of Z or S. -/
theorem conditional (ha : 0 < a) (hv : 0 < V) (l : 0 ≤ L) (r : 1 ≤ R) (b : L ≤ R)
    (i n : ℕ) (hn : 0 < n) {S : Set Ω} (hs : MeasurableSet[p.past i] S)
    {Z : Ω → ℝ} (hz : Measurable[p.past i] Z) :
    let s := choose ha hv
    μ.real (S ∩ {x | |X (i+n) x-Z x| ≤ R}) ≤
      (s.base * (s.H+1) * R^2 / n)^s.exponent * μ.real S := by
  have g := (p.restart i hs hz).power (choose ha hv) ha hv l r b n hn 0
  have m₁ : Measurable (X (i+n)) := (p.seen _).mono (p.sub _) le_rfl
  have m₂ : Measurable Z := hz.mono (p.sub i) le_rfl
  have t := Occupation.band_measurable R (m₁.sub m₂)
  simp only [Pi.sub_apply, sub_zero, measureReal_restrict_apply_univ] at g
  rw [measureReal_restrict_apply t, inter_comm] at g
  exact g

end Walk
end FlagRecovery.SmallBall
