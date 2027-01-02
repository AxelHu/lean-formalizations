module
public import CantorModuli.Restriction

/-!
# Equivalent certificate on the original tree

The marked leaves need one token each. Other leaves impose no demand.
The underlying tree may have arbitrary finite degrees.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset

namespace Forest
variable (T : Forest) {n : ℕ} (s : Finset (T.vertex n))

noncomputable def extendBill (b : (T.pruned s).Charges) : T.Charges :=
  fun i v => if h : v ∈ T.above s i then b i (⟨v,h⟩ : ↥(T.above s i)) else 0

theorem extend_on (b : (T.pruned s).Charges) {i : ℕ}
    (u : (T.pruned s).vertex i) :
    T.extendBill s b i (T.embed s i u) = b i u := by
  have h : T.embed s i u ∈ T.above s i := u.property
  rw [extendBill,dite_eq_left h]
  rfl

theorem sum_pruned (i : ℕ) (f : T.vertex i → ℕ) :
    ∑ u : (T.pruned s).vertex i, f (T.embed s i u) = ∑ v ∈ T.above s i, f v := by
  exact (sum_subtype (p := fun v => v ∈ T.above s i) (T.above s i)
    (fun _ => Iff.rfl) f).symm

theorem sum_all (b : (T.pruned s).Charges) (i : ℕ) :
    ∑ v, T.extendBill s b i v = ∑ u, b i u := by
  have h := T.sum_pruned s i (T.extendBill s b i)
  simp only [T.extend_on] at h
  rw [h]
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  simp [extendBill,hv]

theorem down_pruned {i : ℕ} (u : (T.pruned s).vertex i)
    (f : T.vertex (i+1) → ℕ) :
    ∑ w ∈ (T.pruned s).below u, f (T.embed s (i+1) w) =
      ∑ v ∈ T.above s (i+1), if T.parent i v = T.embed s i u then f v else 0 := by
  rw [below,sum_filter,← T.sum_pruned s]
  apply sum_congr rfl
  intro w _
  have eq : (T.pruned s).parent i w = u ↔
      T.parent i (T.embed s (i+1) w) = T.embed s i u :=
    ⟨fun h => congrArg (T.embed s i) h,fun h => Subtype.ext h⟩
  simp only [eq]

theorem down_all (b : (T.pruned s).Charges) {i : ℕ} (u : (T.pruned s).vertex i) :
    ∑ w ∈ T.below (T.embed s i u), T.extendBill s b (i+1) w =
      ∑ w ∈ (T.pruned s).below u, b (i+1) w := by
  have h := T.down_pruned s u (T.extendBill s b (i+1))
  simp only [T.extend_on] at h
  rw [h,below,sum_filter]
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  simp [extendBill,hv]

/-- A feasible integer allocation, with unused slots allowed. -/
def Budget (p : ℕ → ℕ) (n : ℕ) (a : T.Charges) :=
  ∀ i < n, ∀ u : T.vertex i, ∑ w ∈ T.below u, a (i+1) w ≤ p i * a i u

variable {p : ℕ → ℕ}

theorem extend_budget (hp : ∀ i, 0 < p i) :
    T.Budget p n (T.extendBill s ((T.pruned s).bill p (fun _ => 1) n)) := by
  let b := (T.pruned s).bill p (fun _ => 1) n
  have hb := (T.pruned s).bill_prices p _ hp (fun _ => Nat.one_pos) (T.pruned_live s)
  intro i hi u
  by_cases hu : u ∈ T.above s i
  · let v : (T.pruned s).vertex i := (⟨u,hu⟩ : ↥(T.above s i))
    change ∑ w ∈ T.below (T.embed s i v), T.extendBill s b (i+1) w ≤
      p i * T.extendBill s b i (T.embed s i v)
    rw [T.down_all s b v,T.extend_on]
    simpa only [one_mul] using hb.upper i hi v
  have he : ∀ w ∈ T.below u, T.extendBill s b (i+1) w = 0 := by
    intro w hw
    have hn : w ∉ T.above s (i+1) := by
      intro h
      exact hu ((mem_filter.mp hw).2 ▸ T.has_parent s i w h)
    simp only [extendBill,dite_eq_right hn]
  rw [sum_eq_zero he]
  exact Nat.zero_le _

theorem leaf_demand (p : ℕ → ℕ) (v : T.vertex n) (hv : v ∈ s) :
    0 < T.extendBill s ((T.pruned s).bill p (fun _ => 1) n) n v := by
  have h : v ∈ T.above s n := by rwa [T.top_level]
  simp only [extendBill,dite_eq_left h]
  exact (T.pruned s).bill_pos _ _ _ _ _

end Forest
end CantorModuli.Tree
