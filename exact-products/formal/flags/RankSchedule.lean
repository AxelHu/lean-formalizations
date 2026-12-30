import ColumnRanks
import RobustProbe
import Mathlib.Data.Finset.Sort

/-! Pass from real columns to the numerical prefix data. We sort
the indices before applying the cost, so equal weights do not merge. -/

noncomputable section
namespace FlagRecovery.Probe
open Finset Greedy

structure Schedule (M : Menu) (s : ℝ) (W : List ℝ) : Prop where
  sorted : Ordered W
  initial : ∀ K L : List ℝ, W = K ++ L → ∃ z, M.allowed z K.length ∧ z.weigh s = K.sum
  dominates : ∀ z k, M.allowed z k → ∃ R : List ℝ,
    Ordered R ∧ R.length = k ∧ R.sum = z.weigh s ∧
    ∀ x, count R x ≤ count W x

namespace Columns
variable {ι V : Type*} [DecidableEq ι]
    (c : ι → Budget) (s : ℝ)

def total (S : Finset ι) : Budget :=
  ⟨∑ i ∈ S, (c i).point, ∑ i ∈ S, (c i).flag,
    sum_nonneg fun i _ => (c i).first, sum_nonneg fun i _ => (c i).second⟩

def price (i : ι) := (c i).weigh s

theorem list_sum {L : List ι} (h : L.Nodup) :
    (total c L.toFinset).weigh s = (L.map (price c s)).sum := by
  unfold Budget.weigh total
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, List.sum_toFinset _ h]
  rfl

theorem list_count (w : ι → ℝ) {L : List ι} (h : L.Nodup) (x : ℝ) :
    count (L.map w) x = (cut w L.toFinset x).card := by
  rw [count, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup (h.filter _),List.toFinset_filter]
  simp [cut]

theorem arrange (w : ι → ℝ) (S : Finset ι) (pos : ∀ i ∈ S, 0 < w i) :
    ∃ L : List ι, L.Nodup ∧ L.toFinset = S ∧ Ordered (L.map w) := by
  let le := fun a b => decide (w a ≤ w b)
  let L := S.toList.mergeSort le
  have p : L.Perm S.toList := List.mergeSort_perm _ _
  have m : L.toFinset = S := by
    ext i
    rw [List.mem_toFinset, p.mem_iff, Finset.mem_toList]
  refine ⟨L,p.nodup_iff.mpr S.nodup_toList,m,?_,?_⟩
  · have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simp only [le,decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have all : ∀ a b, (le a b || le b a) = true := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    rw [List.pairwise_map]
    simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort trans all S.toList
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  exact pos _ (Finset.mem_toList.mp (p.mem_iff.mp hi))

variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (v : ι → V)

def options (S : Finset ι) : Menu where
  allowed z k := ∃ T ⊆ S, rk v T = T.card ∧ k = T.card ∧ z = total c T
  empty := by
    refine ⟨∅, empty_subset _,Nat.eq_zero_of_le_zero (rank_bound v ∅),rfl,?_⟩
    simp [free,total]
  limit := rk v S
  bounded := by
    rintro _ _ ⟨T,h,b,rfl,rfl⟩
    exact b.ge.trans (mono v h)

theorem schedule (S : Finset ι) (pos : ∀ i ∈ S, 0 < price c s i) :
    ∃ W, Schedule (options c v S) s W ∧ W.length = rk v S ∧
      (∀ x, count W x = rk v (cut (price c s) S x)) ∧
      ∀ w ∈ W, ∃ i ∈ S, price c s i = w := by
  obtain ⟨G,sub,ind,basis,levels⟩ := greedy v (price c s) S
  obtain ⟨I,nd,eq,ord⟩ := arrange _ G (fun i hi => pos i (sub hi))
  have cnt : ∀ x, count (I.map (price c s)) x = rk v (cut (price c s) S x) := by
    intro x
    rw [list_count _ nd,eq, ← subset_free v (S := cut (price c s) G x) (filter_subset _ G) ind]
    exact congrArg (fun F : Submodule ℝ V => Module.finrank ℝ F) (levels x)
  refine ⟨I.map (price c s), ⟨ord,?_,?_⟩,?_,cnt,?_⟩
  · intro K L h
    obtain ⟨A,B,ab,rfl,rfl⟩ := List.map_eq_append_iff.mp h
    rw [ab] at nd eq
    have da := (List.nodup_append.mp nd).1
    have a : A.toFinset ⊆ G := by rw [← eq,List.toFinset_append]; exact subset_union_left
    exact ⟨total c A.toFinset, ⟨_,a.trans sub,subset_free v a ind,
      by rw [List.length_map,List.toFinset_card_of_nodup da],rfl⟩, list_sum c s da⟩
  · rintro _ _ ⟨T,h,f,rfl,rfl⟩
    obtain ⟨J,d,e,o⟩ := arrange _ T (fun i hi => pos i (h hi))
    refine ⟨J.map (price c s),o,?_,?_,?_⟩
    · rw [List.length_map, ← List.toFinset_card_of_nodup d, e]
    · rw [← list_sum c s d,e]
    intro x
    rw [list_count _ d,e,cnt, ← subset_free v (S := cut (price c s) T x) (filter_subset _ T) f]
    exact mono v (filter_subset_filter _ h)
  · rw [List.length_map, ← List.toFinset_card_of_nodup nd, eq, ← ind, rk,rk,basis]
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact ⟨i, sub (eq ▸ List.mem_toFinset.mpr hi),rfl⟩

end Columns
end FlagRecovery.Probe
