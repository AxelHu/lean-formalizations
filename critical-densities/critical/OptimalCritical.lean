import CriticalFinal
import VarianceRate
import LocalLower
import CrossingCover

/-! Critical fluctuations and the optimum at each budget. Both sides
refer to the same cylinder widths and the same source probability. -/
noncomputable section
namespace Critical.Cantor.Walk
open Tree Real MeasureTheory

def Affordable (n : ℕ) (B : ℝ) (s : Finset Path) :=
  ByDepth n s ∧ price s ≤ exp (-B)

def CoverEstimate (K : Set Point) (p : ℝ) (μ : Measure Point) :=
  ∀ B : ℝ, 0 < B → ∀ n : ℕ, 0 < n →
    (∀ s : Finset Path, Affordable n B s →
      (1/8:ℝ)^120/336 * min (B+1) (√(n:ℝ)) ≤ √(n:ℝ)*μ.real (covered K s)ᶜ) ∧
    (∃ s : Finset Path, Affordable n B s ∧ covered K s = reached K p B n ∧
      √(n:ℝ)*μ.real (covered K s)ᶜ ≤ 2163 * min (B+1) (√(n:ℝ)))

variable {p : ℝ} {K : Set Point}

theorem Centered.cover_estimate (k : Attractor K) (c : Centered p) :
    CoverEstimate K p (source k c.1) := by
  intro B b n a
  constructor
  · rintro s ⟨time,cost⟩
    obtain ⟨u,t,sub,below,mass_le,price_le,left⟩ := c.cheap_descendant k b cost 120
    have ht : ByDepth n t := fun w hw => time w (sub hw)
    have e := c.local_lower k b a below ht price_le
    apply le_trans _ (e.trans (mul_le_mul_of_nonneg_left (measureReal_mono left)
      (sqrt_nonneg _)))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right mass_le (by norm_num))
      (le_min (by linarith) (sqrt_nonneg _))
  · obtain ⟨s,t,le,eq⟩ := crossing_cover k c.1 B n []
    rw [mass_nil,mul_one] at le
    refine ⟨s,⟨by simpa using t,le⟩,eq,?_⟩
    rw [eq,← show reached K p B n = hitSet K p B n [] from rfl,unhit]
    exact (c.two_sided b a).2

/-- A unique critical rate in the stated range, the finite-cover problem
on the actual invariant compactum and an unconditional variance limit. -/
theorem optimal_critical :
    ∃ (K : Set Point) (k : Attractor K) (p : ℝ) (a : Range p) (v : ℝ),
      (∀ Y : Set Point, Attractor Y → Y = K) ∧
      Disjoint (left '' K) (right '' K) ∧
      (20764864052/10^11 < p ∧ p < 20764864061/10^11) ∧
      (∀ q : ℝ, CriticalRate q ↔ q = p) ∧
      IsProbabilityMeasure (source k a) ∧ EqualRates K (source k a) p ∧
      Simultaneous K p (source k a) ∧ CoverEstimate K p (source k a) ∧
      VarianceRate p v ∧ 2950621223/10^10 ≤ v ∧ v ≤ 2950621232/10^10 ∧
      (∀ n : ℕ, 0 < n → |totalVar p n/n-v| ≤ 14/300000000/√(n:ℝ)) ∧
      ∀ (n : ℕ) (u : Path), n*varLo ≤ treeVar p (excess p) n u ∧
        treeVar p (excess p) n u ≤ n*varHi := by
  obtain ⟨K,k,p,a,unique,sep,bias,r,_,_,prob,eq,_,_,images,_⟩ := singular_critical
  have c := critical_iff.mp ((r p).mpr rfl)
  obtain ⟨v,t,l,h,e⟩ := c.rate_estimate
  exact ⟨K,k,p,a,v,unique,sep,bias,r,prob,eq,images,c.cover_estimate k,
    t,l,h,e,c.tree_variance⟩

end Critical.Cantor.Walk
