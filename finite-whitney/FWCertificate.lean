import FWDistances
import FWVolume
import FWCost

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {d n l : ℕ} {T : Set (Fin d → ℝ)}

theorem features_continuous (l : ℕ) (a : Fin d → ℝ) :
    Continuous (fun b => features l (b-a)) := by
  have hp (m : Multiset (Fin d)) :
      Continuous (fun b : Fin d → ℝ => (m.map (b-a)).prod) := by
    induction m using Multiset.induction_on with
    | empty => simp; exact continuous_const
    | @cons j m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Pi.sub_apply]
      exact ((continuous_apply j).sub continuous_const).mul ih
  exact continuous_pi fun w => continuous_const.mul (hp w.2.val)

/-- Scalar norming at a single radius. The variable M makes this formulation
homogeneous. No bound on the size or geometry of T is imposed here. -/
def lowOrders (a : Fin d → ℝ) (T : Set (Fin d → ℝ)) (hle : n ≤ l) (r C : ℝ) : Prop :=
  ∀ c : Words d l → ℝ, ∀ M : ℝ, 0 ≤ M → (∀ i, |c i| ≤ M) →
    (∀ b ∈ T, |features l (b-a) ⬝ᵥ c| ≤ r * M) →
    ∀ i : Words d n, |c (liftWord d hle i)| ≤ C * M

/-- From a local polynomial estimate on a compact set to a list of actual
sample points of length D_l satisfying the determinant inequality. -/
theorem select_certificate (a : Fin d → ℝ) (hT : IsCompact T) (hne : T.Nonempty)
    (hle : n ≤ l) {r C ε : ℝ} (hr : 0 < r) (ht : lowOrders a T hle r C)
    (he : ((d+n).choose n : ℝ) * (C * (((d+l).choose l : ℝ) + 1))^2 ≤ 2 * ε) :
    ∃ b : Words d l → Fin d → ℝ, (∀ i, b i ∈ T) ∧ distanceTest n l a b (r^2) ε := by
  classical
  obtain ⟨X, hx, hs⟩ := finite_observations
    (hT.image (features_continuous l a)) (hne.image _) hr
  choose b hb hX using hx
  refine ⟨b, hb, ?_⟩
  apply distanceTest_of_estimates hle a b (sq_pos_of_pos hr) (sq_nonneg _) he
  have heq : samples l a b = X := funext hX
  rw [heq]
  intro i c
  let R := Real.sqrt (cost X (r^2) c c)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let N : ℝ := Fintype.card (Words d l)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨h₁, h₂⟩ := cost_ranges hr X c
  have hv (v) (hv : v ∈ T) : |features l (v-a) ⬝ᵥ c| ≤ r * ((N+1) * R) := by
    have h := hs c (r*R) (fun j => by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (h₁ j) hr.le) h₂ _ ⟨v, hv, rfl⟩
    exact h.trans (show N * (r*R) ≤ _ by nlinarith [mul_nonneg hr.le hR])
  have hbnd := ht c ((N+1)*R) (by positivity) (fun j =>
    (h₁ j).trans (show R ≤ _ by nlinarith)) hv i
  have he := pow_le_pow_left₀ (abs_nonneg _) hbnd 2
  rw [sq_abs, ← mul_assoc, mul_pow (C * _), show R^2 = cost X (r^2) c c from
    Real.sq_sqrt (cost_nonneg (sq_pos_of_pos hr) X c)] at he
  simpa only [N, words_card] using he

/-- The certificate bounds the low coefficients of *every* polynomial in the box. -/
theorem certificate_norming {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : Fin d → ℝ} {b : ι → Fin d → ℝ} (hb : ∀ i, b i ∈ T) (hle : n ≤ l)
    {ε r C : ℝ} (hr : 0 < r) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hsize : 2 * ((d+n).choose n : ℝ) * ε *
           (((d+l).choose l : ℝ) + Fintype.card ι) ≤ C^2)
    (ht : distanceTest n l a b (r^2) ε) :
    lowOrders a T hle r C := by
  intro c M hM hc hv i
  have hq := distanceTest_estimate hle (sq_pos_of_pos hr) ht c
  have hbnd := ranges_homogeneous hr (samples l a b) c hc (fun j => hv (b j) (hb j))
  rw [words_card] at hbnd
  apply le_of_sq_le_sq _ (mul_nonneg hC hM)
  rw [sq_abs, mul_pow]
  calc
    _ ≤ ∑ j, c (liftWord d hle j)^2 := single_le_sum
      (f := fun j => c (liftWord d hle j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    _ ≤ _ := hq.trans ((mul_le_mul_of_nonneg_left hbnd (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsize (sq_nonneg _)))

end FiniteWhitney
