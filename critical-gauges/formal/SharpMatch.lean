import SharpPreparedFlags
import SharpValue

/-!
## Matching all active diagonal selections

The transfer relation survives any finite real linear combination, hence
also sums with the specified nonnegative branch weights. Ties in either
the diagonal exponents or the active cost branches cause no difficulty.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω ≃ᵐ Ω}
    {h : MeasurePreserving θ μ μ} {H G : Past Ω}

theorem Mirrors.reverse {x y : Lp ℝ 2 μ} (m : Mirrors h H G x y)
    (k : MeasurePreserving θ.symm μ μ) : Mirrors k G H y x := by
  obtain ⟨b,e⟩ := m.transfer
  refine ⟨m.right,m.left,moved h 1 b,?_⟩
  have inv : moved k 1 (moved h 1 b) = b :=
    (moved_inverse (θ := θ.symm) k h (le_refl 1) b).trans (moved_zero k b)
  rw [inv,← neg_sub x y,e,neg_sub]

theorem Matched.reverse {B C : Set (ℝ × Lp ℝ 2 μ)} (m : Matched h H G B C)
    (k : MeasurePreserving θ.symm μ μ) : Matched k G H C B := by
  constructor
  · intro a y hy
    obtain ⟨x,e,t⟩ := m.backward _ _ hy
    exact ⟨x,e,t.reverse k⟩
  · intro a x hx
    obtain ⟨y,e,t⟩ := m.forward _ _ hx
    exact ⟨y,e,t.reverse k⟩

variable [Fintype J]
    {a : K → J → ℝ} {L : J → ℝ} {B C : J → Set (ℝ × Lp ℝ 2 μ)}

def lifted (B : J → Set (ℝ × Lp ℝ 2 μ)) (j : J) := liftTo (jointSpan B) (B j)

omit [Fintype J] in
theorem match_top (m : ∀ j, Matched h H G (B j) (C j)) (j : J)
    (b : ℝ) (x : jointSpan B) (hx : (b,x) ∈ lifted B j) :
    ∃ y : jointSpan C, (b,y) ∈ lifted C j ∧ Mirrors h H G x.val y.val := by
  obtain ⟨y,hy,d⟩ := (m j).forward b x.val hx
  exact ⟨⟨y,in_joint C j _ hy⟩,hy,d⟩

theorem Critical.matched (tie : Critical a (lifted B) L)
    (m : ∀ j, Matched h H G (B j) (C j)) : Critical a (lifted C) L where
  positive := tie.positive
  active := tie.active
  critical := tie.critical
  top j := by
    obtain ⟨x,hx⟩ := tie.top j
    obtain ⟨y,hy,_⟩ := match_top m j (L j) x hx
    exact ⟨y,hy⟩
  maximal j p hp := by
    obtain ⟨x,hx,_⟩ := (m j).backward p.1 p.2.val hp
    exact tie.maximal j (p.1,⟨x,in_joint B j _ hx⟩) hx

variable [IsProbabilityMeasure μ]

theorem match_vectors (m : ∀ j, Matched h H G (B j) (C j))
    (x : jointSpan B) (hx : x ∈ vectors a (lifted B) L) :
    ∃ y : jointSpan C, y ∈ vectors a (lifted C) L ∧ Mirrors h H G x.val y.val := by
  obtain ⟨k,hk,z,hz,rfl⟩ := hx
  choose t ht rel using fun j => match_top m j (L j) (z j) (hz j)
  refine ⟨∑ j, a k j • t j,⟨k,hk,t,ht,rfl⟩,?_⟩
  change Mirrors h H G ((jointSpan B).subtype _) ((jointSpan C).subtype _)
  rw [map_sum,map_sum]
  exact Mirrors.sum univ fun j => (rel j).smul (a k j)

end FlagRecovery.Barrier.Passage.Sharp
end
