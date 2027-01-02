module
public import PrefixChoice.TradeCounts

/-!
# A rooted word language determines its full connected component
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

variable {T D : Board U} {s t z : ℤ} {a b w : RouteWord U}

def island (T : Board U) (s : ℤ) : Finset ℤ :=
  T.places.filter fun z => ∃ w, can T s w ∧ finish T s w = z

theorem mem_island : z ∈ island T s ↔ ∃ w, can T s w ∧ finish T s w = z := by
  unfold island
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨w,hw,rfl⟩ := h
  exact arrive hw

theorem belongs (hs : s ∈ T.places) : s ∈ island T s :=
  mem_island.mpr ⟨[],hs,rfl⟩

theorem inside (h : t ∈ island T s) : t ∈ T.places := (mem_filter.mp h).1

theorem follow (ht : t ∈ island T s) (ha : can T t w) : finish T t w ∈ island T s := by
  obtain ⟨a,h,rfl⟩ := mem_island.mp ht
  exact mem_island.mpr ⟨a++w,can_append.mpr ⟨h,ha⟩,finish_append _ _ _ _⟩

def routeTo (T : Board U) (s z : ℤ) :=
  if h : z ∈ island T s then (mem_island.mp h).choose else []

theorem route_spec (h : z ∈ island T s) :
    can T s (routeTo T s z) ∧ finish T s (routeTo T s z) = z := by
  unfold routeTo
  rw [dite_eq_left h]
  exact (mem_island.mp h).choose_spec

def transfer (T D : Board U) (s t z : ℤ) := finish D t (routeTo T s z)

theorem same.transfer_end (he : same T D s t) (hw : can T s w) :
    transfer T D s t (finish T s w) = finish D t w := by
  have hh := route_spec (mem_island.mpr (show ∃ a, can T s a ∧
    finish T s a = finish T s w from ⟨w,hw,rfl⟩))
  exact (he.ends hh.1 hw).mp hh.2

theorem same.here (he : same T D s t) (hz : z ∈ island T s) :
    transfer T D s t z ∈ island D t :=
  mem_island.mpr ⟨_,(he _).mp (route_spec hz).1,rfl⟩

theorem same.reverse (he : same T D s t) : same D T t s := fun w => (he w).symm

theorem same.back_here (he : same T D s t) (hz : z ∈ island T s) :
    transfer D T t s (transfer T D s t z) = z :=
  (he.reverse.transfer_end ((he _).mp (route_spec hz).1)).trans (route_spec hz).2

theorem same.next (he : same T D s t) (hz : z ∈ island T s) :
    same T D z (transfer T D s t z) := by
  obtain ⟨a,ha,rfl⟩ := mem_island.mp hz
  rw [he.transfer_end ha]
  intro w
  have h := he (a++w)
  rwa [can_append,can_append,and_iff_right ha,and_iff_right ((he a).mp ha)] at h

theorem same.transports (he : same T D s t) (hz : z ∈ island T s) (hw : can T z w) :
    transfer T D s t (finish T z w) = finish D (transfer T D s t z) w := by
  obtain ⟨a,ha,rfl⟩ := mem_island.mp hz
  rw [he.transfer_end ha,← finish_append,← finish_append]
  exact he.transfer_end (can_append.mpr ⟨ha,hw⟩)

theorem same.component (he : same T D s t) :
    agrees T D (island T s) (island D t) := by
  intro w
  refine card_bij' (fun z _ => transfer T D s t z) (fun z _ => transfer D T t s z)
    ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨he.here ha,(he.next ha w).mp hb⟩
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨he.reverse.here ha,(he.reverse.next ha w).mp hb⟩
  · exact fun z hz => he.back_here (mem_filter.mp hz).1
  exact fun z hz => he.reverse.back_here (mem_filter.mp hz).1

end Route

end PrefixChoice.Trade
