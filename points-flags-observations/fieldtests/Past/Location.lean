import Triangles.Recovery

/-! # The last head strictly below the information cost -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Past
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Cost

open Mesh
variable {d m k : ℕ} {c : Block m} {e : Block d} {s D t g : ℝ} {l : Fin d}

def prefixSum (e : Block d) {k : ℕ} (h : k ≤ d) :=
  ∑ i : Fin k, e (Fin.castLE h i)

lemma same_cost (σ : Fin d ≃ Fin m) (he : ∀ i, c (σ i) = e i) (t : ℝ) :
    payment c t = payment e t := by
  unfold payment
  rw [← Equiv.sum_comp σ]
  simp only [Mesh.gaps,he]

lemma at_split (hk : k ≤ d) (h₁ : ∀ i : Fin d, i.val < k → e i ≤ t)
    (h₂ : ∀ i : Fin d, k ≤ i.val → t ≤ e i) :
    payment e t = (k:ℝ) * t - prefixSum e hk := by
  let s := Finset.univ.filter fun i : Fin d ↦ i.val < k
  have h₀ : ∑ i ∈ s, Mesh.gaps e t i = payment e t := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hn
    have hi : k ≤ i.val := Nat.le_of_not_gt (fun h ↦ hn (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩))
    exact max_eq_right (sub_nonpos.mpr (h₂ i hi))
  have h₃ : ∑ i : Fin k, (t - e (Fin.castLE hk i)) = ∑ j ∈ s, Mesh.gaps e t j := by
    apply Finset.sum_bij (fun i _ ↦ Fin.castLE hk i)
    · exact fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
    · intro i _ j _ h
      exact Fin.ext (congrArg (fun x : Fin d ↦ x.val) h)
    · intro j hj
      exact ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩,Finset.mem_univ _,rfl⟩
    · intro i _
      exact (max_eq_left (sub_nonneg.mpr (h₁ (Fin.castLE hk i) i.isLt))).symm
  rw [← h₀,← h₃,Finset.sum_sub_distrib]
  simp [prefixSum]

lemma at_index (he : Monotone e) (i : Fin d) :
    payment e (e i) = (i.val:ℝ) * e i - prefixSum e i.isLt.le :=
  at_split i.isLt.le (fun _ h ↦ he (Fin.le_def.mpr h.le))
    (fun _ h ↦ he (Fin.le_def.mpr h))

lemma ordered (hg : 0 < g) (hh : Gaps e g) : StrictMono e := by
  intro i j hij
  exact (lt_add_of_pos_right _ hg).trans_le (hh j i hij)

end Cost

section Edges

open Mesh
variable {d m k : ℕ} {c : Block m} {e : Block d} {s D t g : ℝ} {l : Fin d}

lemma prefix_succ (e : Block d) (l : Fin d) :
    prefixSum e (show l.val+1 ≤ d from l.isLt) = prefixSum e l.isLt.le + e l := by
  unfold prefixSum
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Indices in the chart are zero-based. The first l entries are strictly
cheaper, even when the dimension is an integer. -/
structure Edge (e : Block d) (s D : ℝ) (l : Fin d) : Prop where
  lower : (l.val:ℝ) < D
  upper : D ≤ (l.val:ℝ)+1
  deficit : D < d
  balance : s + payment e (e l) = D * e l

def dimension (e : Block d) (s : ℝ) (l : Fin d) :=
  (l.val:ℝ) + (s - prefixSum e l.isLt.le) / e l

theorem edge (he : Monotone e) (hp : 0 < e l)
    (ha : prefixSum e l.isLt.le < s) (hb : s ≤ prefixSum e l.isLt)
    (hs : s < prefixSum e (le_refl d)) : Edge e s (dimension e s l) l := by
  rw [prefix_succ] at hb
  have h₁ : 0 < (s - prefixSum e l.isLt.le) / e l := div_pos (sub_pos.mpr ha) hp
  have h₂ : (s - prefixSum e l.isLt.le) / e l ≤ 1 := by
    rw [div_le_one hp]
    linarith only [hb]
  constructor
  · exact lt_add_of_pos_right _ h₁
  · exact add_le_add le_rfl h₂
  · rcases (show l.val+1 ≤ d from l.isLt).eq_or_lt with ha|ha
    · have ht : prefixSum e l.isLt = prefixSum e (le_refl d) := by
        have hh : l.val+1 = d := by omega
        exact congrArg (fun i : Fin (d+1) ↦ prefixSum e (Nat.le_of_lt_succ i.isLt))
          (show (⟨l.val+1,Nat.lt_succ_of_le l.isLt⟩ : Fin (d+1)) = ⟨d,by omega⟩ from Fin.ext hh)
      rw [← ht,prefix_succ] at hs
      have h₃ : (s - prefixSum e l.isLt.le) / e l < 1 := by
        rw [div_lt_one hp]
        linarith only [hs]
      unfold dimension
      exact (add_lt_add_right h₃ _).trans_eq (by exact_mod_cast ha)
    · exact (add_le_add le_rfl h₂).trans_lt (by exact_mod_cast ha)
  rw [at_index he,dimension,add_mul,div_mul_cancel₀ _ hp.ne']
  ring

end Edges

section Index

open Mesh
variable {d m k : ℕ} {c : Block m} {e : Block d} {s D t g : ℝ} {l : Fin d}

lemma first_hit (hs : 0 < s) (ht : s ≤ prefixSum e (le_refl d)) :
    ∃ l : Fin d, prefixSum e l.isLt.le < s ∧ s ≤ prefixSum e l.isLt := by
  have hex : ∃ n : ℕ, ∃ h : n ≤ d, s ≤ prefixSum e h := ⟨d,le_refl _,ht⟩
  have hm := Nat.find_spec hex
  have hn : ∀ j : ℕ, j < Nat.find hex → ∀ h : j ≤ d, prefixSum e h < s := by
    intro j hj h
    exact lt_of_not_ge fun hu ↦ Nat.find_min hex hj ⟨h,hu⟩
  generalize Nat.find hex = n at hn hm
  obtain ⟨h,hb⟩ := hm
  cases n with
  | zero =>
    have h₀ : prefixSum e h = 0 := by simp [prefixSum]
    exact False.elim ((not_le_of_gt hs) (hb.trans_eq h₀))
  | succ k =>
    exact ⟨⟨k,h⟩,hn k (Nat.lt_succ_self k) (by omega),hb⟩

/-- The Lyapunov dimension, with the index chosen from the left at an endpoint. -/
def lyapunov (e : Block d) (s : ℝ) :=
  if h : 0 < s ∧ s ≤ prefixSum e (le_refl d) then
    dimension e s (first_hit h.1 h.2).choose
  else if 0 < s then (d:ℝ) else 0

theorem locate (he : Monotone e) (hp : ∀ i, 0 < e i)
    (hs : 0 < s) (ht : s < prefixSum e (le_refl d)) :
    ∃ l : Fin d, prefixSum e l.isLt.le < s ∧ Edge e s (lyapunov e s) l := by
  have h := first_hit hs ht.le
  obtain ⟨ha,hb⟩ := h.choose_spec
  rw [lyapunov,dif_pos ⟨hs,ht.le⟩]
  exact ⟨h.choose,ha,edge he (hp _) ha hb ht⟩

end Index

end Past
end
