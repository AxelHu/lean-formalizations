import GridCount
import AveragingTest

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Growth Real

/-- Once the common constants in the mean and exponential approximation
are fixed, a single exponent works for every number of levels, every
finite base space and every family of partitions. An atom may intersect
the event in arbitrary proportion. -/
theorem exponential_bound {δ C β : ℝ}
    (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C) (hb : 0 < β) :
    ∃ b > (0:ℝ), ∃ M : ℕ, 0 < M ∧
    ∀ {Ω ι : Type} {s : Finset Ω} {G : Finset ι} {T : ι → Tree Ω}
      {p q : Ω → ℝ} {X : ι → Ω → ℕ → ℝ} {L : ℕ} {N : ℝ}
      {mark : ι → ℕ → Ω → ℝ},
      (∀ j ∈ G, (T j).root = s) →
      (∀ j ∈ G, Law (T j) p q (X j)) →
      (∀ j ∈ G, ∀ i < L, ∀ x ∈ s, mark j i x ≤ 1) →
      (∀ j ∈ G, ∀ i < L, ∀ Q ∈ (T j).levels i,
        ∀ x ∈ Q, 0 < mark j i x → 0 < q x →
          Nonempty (Approx (T j) p q δ C β L i Q) ∧ i+M ≤ L ∧
          (C/2) * exp (-(((L-i:ℕ):ℝ)*β)) * (∑ y ∈ Q, p y) ≤
            δ/8 * ∑ y ∈ Q, q y) →
      (∀ x ∈ s, 0 < q x → N ≤ ∑ j ∈ G, ∑ i ∈ range L, mark j i x) →
      G.Nonempty → 0 < ∑ x ∈ s, p x →
      ∑ x ∈ s, q x ≤ (∑ x ∈ s, p x) * exp (-(b*N)/G.card) := by
  obtain ⟨a,M,ch⟩ := choose_constants hd hd' hc hb
  have hr := rate_pos ch.positive
  refine ⟨rate a * (δ/4), by positivity, M, ch.start, ?_⟩
  intro Ω ι s G T p q X L N mark root law hm test hn hg hp
  refine tree_estimate ch.positive hd root law hm ?_ hn hg hp
  intro j hj i hi Q hQ x hx hx' hq
  obtain ⟨⟨F⟩,room,small⟩ := test j hj i hi Q hQ x hx hx' hq
  exact ⟨F.test (law j hj) hQ ch hc hb room small⟩

end Cells
end FlagRecovery.Density
