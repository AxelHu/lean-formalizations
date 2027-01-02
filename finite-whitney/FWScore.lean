import FWFekete

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {X ι : Type*} [MetricSpace X] [DecidableEq ι]
   {u : ℝ} {s : Finset ι} {i : ι} {v : ι → X} {A : Set X}

def score (u : ℝ) (s : Finset ι) (v : ι → X) : ℝ :=
  volumeSq s v / (u^2)^s.card

theorem score_split (u : ℝ) (v : ι → X) (hi : i ∈ s) :
    score u s v =
      score u (s.erase i) v * ((∏ j ∈ s.erase i, dist (v i) (v j))^2 / u^2) := by
  unfold score
  rw [volumeSq_split v hi,div_mul_div_comm,← pow_succ,card_erase_add_one hi]

structure Maximizes (A : Set X) (u : ℝ) (s : Finset ι) (v : ι → X) : Prop where
  scale : 0 < u
  nodes : ∀ j, v j ∈ A
  best : ∀ t : Finset ι, ∀ w : ι → X, (∀ j, w j ∈ A) → score u t w ≤ score u s v

theorem maximize [Fintype ι] (hc : IsCompact A) (hne : A.Nonempty) (ht : 0 < u) :
    ∃ (s : Finset ι) (v : ι → X), Maximizes A u s v := by
  obtain ⟨a,ha⟩ := hne
  have hp : IsCompact {v : ι → X | ∀ i, v i ∈ A} :=
    isCompact_pi_infinite (s := fun _ => A) fun _ => hc
  have h (s : Finset ι) := hp.exists_isMaxOn ⟨fun _ => a,fun _ => ha⟩
    (show ContinuousOn (score u s) _ from
      ((volumeSq_continuous s).div_const _).continuousOn)
  choose f hf hm using h
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun t => score u t (f t)) univ_nonempty
  exact ⟨s,f s,ht,hf s,fun t _ hw => (hm t hw).trans (hs _ (mem_univ _))⟩

namespace Maximizes

theorem positive (h : Maximizes A u s v) : 0 < score u s v := by
  apply lt_of_lt_of_le _ (h.best ∅ v h.nodes)
  simp [score,volumeSq]

theorem injective (h : Maximizes A u s v) : Set.InjOn v s := by
  have ht := h.scale
  apply inj_of_volumeSq
  have hp := h.positive
  unfold score at hp
  exact (div_pos_iff_of_pos_right (by positivity)).mp hp

theorem deletion (h : Maximizes A u s v) (hi : i ∈ s) :
    u ≤ ∏ j ∈ s.erase i, dist (v i) (v j) := by
  have ht := h.scale
  have hm := h.best (s.erase i) v h.nodes
  have hp : 0 < score u (s.erase i) v :=
    div_pos (volumeSq_pos (h.injective.mono (by exact_mod_cast erase_subset i s))) (by positivity)
  rw [score_split u v hi] at hm
  have hh := le_of_mul_le_mul_left ((mul_one _).le.trans hm) hp
  apply le_of_sq_le_sq _ (prod_nonneg fun _ _ => dist_nonneg)
  simpa only [one_mul] using (le_div_iff₀ (sq_pos_of_pos ht)).mp hh

theorem replacement (h : Maximizes A u s v) (hi : i ∈ s) {x : X} (hx : x ∈ A) :
    ∏ j ∈ s.erase i, dist x (v j) ≤ ∏ j ∈ s.erase i, dist (v i) (v j) := by
  have ht := h.scale
  apply replace_one h.nodes h.injective _ hi hx
  intro w hw
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (u^2)^s.card)).mp (h.best s w hw)

end Maximizes

end FiniteWhitney
