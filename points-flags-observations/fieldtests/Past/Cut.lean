import Past.Location

/-! # A profitable cut between adjacent rates -/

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

section Schedule

open Mesh
variable {d m k : ℕ} {c : Block m} {e : Block d} {s D t g : ℝ} {l : Fin d}
variable {i j : Fin d}

def floorIndex (j : Fin d) : Fin d := ⟨0,Nat.zero_lt_of_lt j.isLt⟩

def plan (e : Block d) (s D : ℝ) (i j : Fin d) : Rates j.val where
  u := e i
  t := e j
  c := e (floorIndex j)
  S := prefixSum e j.isLt.le
  D := D
  q := min (j.val:ℝ) D
  s := s

lemma before (he : Monotone e) (hij : i.val+1 = j.val) :
    payment e (e i) = (j.val:ℝ)*e i - prefixSum e j.isLt.le :=
  at_split j.isLt.le (fun _ h ↦ he (Fin.le_def.mpr (by omega)))
    (fun _ h ↦ he (Fin.le_def.mpr (by omega)))

lemma split (he : Monotone e) (s D : ℝ) (i j : Fin d) :
    Split j.isLt.le (plan e s D i j) e :=
  ⟨fun _ ↦ he (Fin.le_def.mpr (Nat.zero_le _)),fun _ h ↦ he (Fin.le_def.mpr h),rfl⟩

lemma affordable (he : Monotone e)
    (hd : (j.val:ℝ) ≤ D) (h : s + payment e (e j) = D*e j) :
    (plan e s D i j).margin = (1 + (j.val:ℝ) - D) * (e j - e i) := by
  rw [at_index he] at h
  simp only [Rates.margin,Rates.boxes,plan,min_eq_left hd]
  linarith only [h]

lemma below_one (he : Monotone e) (hi : i.val = 0) (hj : j.val = 1)
    (hd : D ≤ 1) (h : s + payment e (e i) = D*e i) :
    (plan e s D i j).margin = D * (e j - e i) := by
  rw [before he (show i.val+1 = j.val by omega)] at h
  have hn : (j.val:ℝ) = 1 := by exact_mod_cast hj
  have h₀ : floorIndex j = i := Fin.ext hi.symm
  simp only [Rates.margin,Rates.boxes,plan,h₀,hn,min_eq_right hd]
  rw [hn] at h
  linarith only [h]

end Schedule

section Choose

open Mesh
variable {d m k : ℕ} {c : Block m} {e : Block d} {s D t g : ℝ} {l : Fin d}
variable {i j : Fin d}

lemma abundant (he : StrictMono e) (hij : i.val+1 = j.val)
    (hd : (j.val:ℝ) ≤ D) (hd' : D < (j.val:ℝ)+1) (h : s + payment e (e j) = D*e j) :
    0 < (plan e s D i j).margin := by
  rw [affordable he.monotone hd h]
  exact mul_pos (by linarith only [hd']) (sub_pos.mpr (he (Fin.lt_def.mpr (by omega))))

lemma endpoint (he : Monotone e) (hij : i.val+1 = j.val)
    (hd : D = (j.val:ℝ)) (h : s + payment e (e i) = D*e i) :
    s + payment e (e j) = D*e j := by
  rw [before he hij,hd] at h
  rw [at_index he,hd]
  linarith only [h]

theorem cut (hd : 2 ≤ d) (he : StrictMono e) (h : Edge e s D l) :
    ∃ i j : Fin d, i.val+1 = j.val ∧ 0 < (plan e s D i j).margin := by
  have h₁ := h.lower
  have h₂ := h.upper
  by_cases hl : l.val = 0
  · rw [hl,Nat.cast_zero] at h₁ h₂
    let j : Fin d := ⟨1,hd⟩
    have hij : l.val+1 = j.val := by simp [hl,j]
    refine ⟨l,j,hij,?_⟩
    rw [below_one he.monotone hl rfl (by linarith only [h₂]) h.balance]
    exact mul_pos h₁ (sub_pos.mpr (he (Fin.lt_def.mpr (by omega))))
  rcases h₂.eq_or_lt with hh|hh
  · have hlt : l.val+1 < d := by exact_mod_cast hh.symm.trans_lt h.deficit
    let j : Fin d := ⟨l.val+1,hlt⟩
    have hj : D = (j.val:ℝ) := by simpa [j] using hh
    refine ⟨l,j,rfl,abundant he rfl hj.ge (by linarith only [hj]) ?_⟩
    exact endpoint he.monotone rfl hj h.balance
  let i : Fin d := ⟨l.val-1,by omega⟩
  have hi : i.val+1 = l.val := Nat.sub_add_cancel (by omega)
  exact ⟨i,l,hi,abundant he hi h₁.le hh h.balance⟩

end Choose

section Gap

open Mesh
variable {d m k : ℕ} {c : Block m} {e : Block d} {s D t g : ℝ} {l : Fin d}

lemma common_gap (he : StrictMono e) (hd : 2 ≤ d) : ∃ g : ℝ, 0 < g ∧ Gaps e g := by
  let s := Finset.univ.filter (fun i : Fin d × Fin d ↦ i.1 < i.2)
  have hn : s.Nonempty := by
    refine ⟨(⟨0,by omega⟩,⟨1,hd⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact Nat.zero_lt_one
  obtain ⟨i,hi,ha⟩ := Finset.exists_min_image s (fun x ↦ e x.2-e x.1) hn
  refine ⟨_,sub_pos.mpr (he (Finset.mem_filter.mp hi).2),fun j k h ↦ ?_⟩
  have ht : e i.2 - e i.1 ≤ e j - e k :=
    ha (k,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact add_le_of_le_sub_left ht

end Gap

end Past
end
