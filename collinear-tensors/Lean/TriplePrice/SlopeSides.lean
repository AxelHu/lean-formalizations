module
public import TriplePrice.SlopeMaximum

@[expose] public section
noncomputable section
namespace TriplePrice.Flags
open Module Submodule Finset

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]

namespace Degree
variable (D : Degree K W)


/-- At distinct parameters even arbitrary maximizing choices are nested. -/
theorem across {u v : ℝ} (huv : u < v) {P Q : Submodule K W}
    (hp : D.Wins u P) (hq : D.Wins v Q) : Q ≤ P := by
  by_contra hn
  have hn' : P ⊓ Q < Q := lt_of_le_not_ge inf_le_right (fun h => hn (h.trans inf_le_left))
  have hs : size (P ⊓ Q) < size Q := by
    unfold size
    exact_mod_cast finrank_lt_finrank_of_lt hn'
  have h : D.score u (P ⊓ Q) < D.score u Q := by
    have hh := hq (P ⊓ Q)
    unfold score at hh ⊢
    linarith only [hh, mul_pos (sub_pos.mpr huv) (sub_pos.mpr hs)]
  linarith only [D.supermod u P Q, hp (P ⊔ Q), h]

/-- In any fixed direction the maximizing step at a sufficiently small
positive displacement already maximizes the original score. -/
theorem nearby (u d : ℝ) : ∃ t : ℝ, 0 < t ∧ D.Wins u (D.step (u + t*d)) := by
  obtain ⟨C, hc⟩ := D.candidates
  obtain ⟨t, ht, _, ht'⟩ := Profile.preserve_comparisons
    (fun i => D.score u (C i)) (fun i => -d * size (C i))
  let v := u + t*d
  let P := D.step v
  obtain ⟨i, hi, hdi⟩ := hc P
  have eq : D.value (C i) = D.value P := by
    have hh : D.score v (C i) ≤ D.score v P := D.optimal v _
    unfold score at hh
    rw [hi] at hh
    linarith only [hh, hdi]
  refine ⟨t, ht, ?_⟩
  intro Q
  obtain ⟨j, hj, hdj⟩ := hc Q
  change D.score u Q ≤ D.score u P
  by_contra! hv
  have hcmp : D.score u (C i) < D.score u (C j) := by
    unfold score at hv ⊢
    rw [hi, eq, hj]
    linarith only [hv, hdj]
  have hh : D.score v (C j) ≤ D.score v P := D.optimal v _
  have hlt := ht' t ht le_rfl i j hcmp
  unfold score at hlt hh
  rw [hi, eq] at hlt
  unfold v at hh
  linarith only [hlt, hh]

theorem left (u : ℝ) : ∃ t < u, D.step t = D.step u := by
  obtain ⟨s, hs, h⟩ := D.nearby u (-1)
  have hu : u + s * (-1) < u := by linarith
  exact ⟨_, hu, le_antisymm (D.largest u h) (D.antitone_step hu.le)⟩

theorem right_exists (u : ℝ) :
    ∃ t > u, D.Wins u (D.step t) ∧ ∀ v > u, D.step v ≤ D.step t := by
  obtain ⟨s, hs, h⟩ := D.nearby u 1
  exact ⟨u + s*1, by linarith, h, fun v hv => D.across hv h (D.optimal v)⟩

def above (u : ℝ) := D.step (D.right_exists u).choose

theorem above_wins (u : ℝ) : D.Wins u (D.above u) := (D.right_exists u).choose_spec.2.1

theorem above_iff (u : ℝ) (x : W) : x ∈ D.above u ↔ ∃ v > u, x ∈ D.step v :=
  ⟨fun h => ⟨_, (D.right_exists u).choose_spec.1, h⟩, by
    rintro ⟨v, hv, h⟩
    exact (D.right_exists u).choose_spec.2.2 _ hv h⟩

end Degree
end TriplePrice.Flags
