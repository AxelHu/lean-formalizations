import Masked.Divergence
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # A finite coordinate chart and its covering bound -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Cube

open scoped Classical
variable {X I : Type*} [Fintype I] {P : Finset X} {z : X → I → ℝ}

namespace Cube

/-- The chart need only be injective on one finite cell. Adding
isolated points gives a genuine metric on the whole input type. -/
def rho (P : Finset X) (z : X → I → ℝ) (a b : X) :=
  if a ∈ P ∧ b ∈ P then dist (z a) (z b) else if a = b then 0 else 2

lemma inside {a b : X} (ha : a ∈ P) (hb : b ∈ P) :
    rho P z a b = dist (z a) (z b) := by simp [rho,ha,hb]

lemma nn (a b : X) : 0 ≤ rho P z a b := by
  unfold rho
  split
  · exact dist_nonneg
  split <;> norm_num

lemma symmetry (a b : X) : rho P z a b = rho P z b a := by
  unfold rho
  simp only [and_comm,dist_comm,eq_comm]

structure Good (P : Finset X) (z : X → I → ℝ) : Prop where
  inj : Set.InjOn z (↑P : Set X)
  small : ∀ a ∈ P, ∀ b ∈ P, dist (z a) (z b) ≤ 1

theorem Good.bound (h : Good P z) (a b : X) : rho P z a b ≤ 2 := by
  unfold rho
  split
  · next he => exact (h.small a he.1 b he.2).trans (by norm_num)
  split <;> norm_num

def box (h : Good P z) : Frame X where
  base := P
  dist := rho P z
  zero := by intro x; simp [rho]
  sym := symmetry
  pos := by
    intro a b hab
    unfold rho
    split
    · next he => exact dist_pos.mpr (fun e => hab (h.inj he.1 he.2 e))
    norm_num
  tri := by
    intro a b c
    by_cases hab : a = b
    · subst b; simp [rho]
    by_cases hbc : b = c
    · subst c; simp [rho]
    by_cases hl : a ∈ P ∧ b ∈ P
    · by_cases hr : b ∈ P ∧ c ∈ P
      · rw [inside hl.1 hr.2,inside hl.1 hl.2,inside hr.1 hr.2]
        exact dist_triangle _ _ _
      have hu : rho P z b c = 2 := by simp only [rho,if_neg hr,if_neg hbc]
      rw [hu]
      exact (h.bound a c).trans (le_add_of_nonneg_left (nn _ _))
    have hu : rho P z a b = 2 := by simp only [rho,if_neg hl,if_neg hab]
    rw [hu]
    exact (h.bound a c).trans (le_add_of_nonneg_right (nn _ _))
  bounded := by
    intro a ha b hb
    rw [inside ha hb]
    exact h.small _ ha _ hb

theorem maximum [Nonempty I] (u v : I → ℝ) :
    ∃ i, dist u v = |u i-v i| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => dist (u i) (v i))
    Finset.univ_nonempty
  refine ⟨i,?_⟩
  rw [← Real.dist_eq]
  exact le_antisymm ((dist_pi_le_iff dist_nonneg).mpr (fun j => hi j (Finset.mem_univ _)))
    (dist_le_pi_dist u v i)

end Cube

end Cube

section Bin

open scoped Classical
namespace Cube
variable {X I : Type*} [Fintype I] {P : Finset X} {z : X → I → ℝ}

def bin (x : ℝ) : Fin 4 :=
  if x ≤ -(1/2) then 0 else if x ≤ 0 then 1 else if x ≤ 1/2 then 2 else 3

theorem same {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (he : bin u = bin v) :
    2 * |u-v| ≤ 1 := by
  have h1 := abs_le.mp hu
  have h2 := abs_le.mp hv
  suffices |u-v| ≤ 1/2 by linarith
  unfold bin at he
  split_ifs at he
  all_goals try exact absurd he (by decide)
  all_goals
    apply abs_le.mpr
    constructor <;> linarith

def tag (z : X → I → ℝ) (j : ℕ) (a b : X) := fun i => bin (2^j * (z b i - z a i))

theorem side (h : Good P z) {j : ℕ} {a b : X} (ha : a ∈ P) (hb : b ∈ P)
    (he : (box h).d j a b ≤ 1) (i : I) : |2^j * (z b i - z a i)| ≤ 1 := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j),← Real.dist_eq]
  apply (mul_le_mul_of_nonneg_left (dist_le_pi_dist (z b) (z a) i) (by positivity : 0 ≤ (2:ℝ)^j)).trans
  rw [dist_comm,← inside ha hb]
  exact he

theorem near [Nonempty I] (h : Good P z) {j : ℕ} {a b c : X}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hb' : (box h).d j a b ≤ 1) (hc' : (box h).d j a c ≤ 1)
    (he : tag z j a b = tag z j a c) : (box h).d (j+1) b c ≤ 1 := by
  obtain ⟨i,hi⟩ := maximum (z b) (z c)
  have ht := same (side h ha hb hb' i) (side h ha hc hc' i) (congrFun he i)
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j)] at ht
  change 2^(j+1) * rho P z b c ≤ 1
  rw [inside hb hc,hi,pow_succ',mul_assoc]
  exact ht

end Cube

end Bin

section Net

open scoped Classical
namespace Cube

variable {X I : Type*} [Fintype I] [Nonempty I] {P : Finset X} {z : X → I → ℝ}

theorem Good.doubling (h : Good P z) {D : ℕ} (hd : 4^Fintype.card I ≤ D) :
    (box h).Doubling D := by
  intro j a
  by_cases ha : a ∈ P
  · let meets := fun (c : I → Fin 4) (x : X) =>
      x ∈ P ∧ (box h).d j a x ≤ 1 ∧ tag z j a x = c
    have pick (c : I → Fin 4) : ∃ x, (∃ y, meets c y) → meets c x := by
      by_cases he : ∃ y, meets c y
      · obtain ⟨y,hy⟩ := he
        exact ⟨y,fun _ => hy⟩
      exact ⟨a,fun h' => (he h').elim⟩
    choose f hf using pick
    refine ⟨Finset.univ.image f, Finset.card_image_le.trans ?_, ?_⟩
    · simpa using hd
    intro y hy hb
    have ht := hf (tag z j a y) ⟨y,hy,hb,rfl⟩
    exact ⟨_,Finset.mem_image_of_mem f (Finset.mem_univ _),
      near h ha ht.1 hy ht.2.1 hb ht.2.2⟩
  refine ⟨∅,Nat.zero_le _,?_⟩
  intro y hy hb
  have hne : a ≠ y := fun e => ha (e.symm ▸ (show y ∈ P from hy))
  change (2:ℝ)^j * rho P z a y ≤ 1 at hb
  simp only [rho,ha,false_and,if_false,hne] at hb
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]

end Cube

end Net

end LocalTest.Masked
end
