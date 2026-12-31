module
public import CommutingLifts.LieVerticesCountingStops
public import Mathlib.Data.Nat.Find

/-!
# Stopping a uniformly conjugated chain of free elementary subgroups
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin

/-- Only the entries through d are used. -/
structure Chain (p n d : ℕ) where
  term : ℕ → Subgroup (Sn n)
  zero : term 0 = ⊥
  mono : ∀ {i j}, i ≤ j → j ≤ d → term i ≤ term j
  good : ∀ i, i ≤ d → Supported (term i) (Letter n) p
  level : ∀ i, i ≤ d → height p (term i) = i
  maximal : ¬p^(d+1) ∣ n

namespace Chain

variable {p n d : ℕ} (C : Chain p n d) (T : Subgroup (Sn n)) (g : Sn n)

def last := Nat.findGreatest (fun j => move g (C.term j) ≤ T) d

def observed := (move g (C.term (C.last T g))).subgroupOf T

theorem last_le : C.last T g ≤ d := Nat.findGreatest_le _

theorem last_hit : move g (C.term (C.last T g)) ≤ T := by
  have h : move g (C.term 0) ≤ T := by rw [C.zero, move, Subgroup.map_bot]; exact bot_le
  exact Nat.findGreatest_spec (P := fun j => move g (C.term j) ≤ T) (Nat.zero_le d) h

theorem last_iff {b : ℕ} (hb : b ≤ d) :
    C.last T g = b ↔ move g (C.term b) ≤ T ∧
      (b < d → ¬move g (C.term (b+1)) ≤ T) := by
  constructor
  · intro h
    refine ⟨h ▸ C.last_hit T g,fun hbd => ?_⟩
    exact (Nat.findGreatest_eq_iff.mp h).2.2 (Nat.lt_succ_self b) hbd
  · rintro ⟨hh,hn⟩
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨hb,fun _ => hh,?_⟩
    intro j hj hjd hq
    exact hn (hj.trans_le hjd) (((move_le g).mpr (C.mono hj hjd)).trans hq)

theorem lifted : liftSub (C.observed T g) = move g (C.term (C.last T g)) :=
  lift_restrict (C.last_hit T g)

theorem admissible : Supported (C.observed T g) (Letter n) p := by
  rw [← lift_supported,C.lifted]
  exact (move_conjugate g _).supported (C.good _ (C.last_le T g))

theorem observed_height : height p (C.observed T g) = C.last T g := by
  rw [← lift_height,C.lifted,(move_conjugate _ _).level,C.level _ (C.last_le T g)]

theorem observed_iff {V : Subgroup T} {b : ℕ} (hb : b ≤ d)
    (hV : height p V = b) :
    C.observed T g = V ↔ move g (C.term b) = liftSub V ∧
      (b < d → ¬move g (C.term (b+1)) ≤ T) := by
  constructor
  · intro h
    have hlast := C.observed_height T g
    rw [h,hV] at hlast
    refine ⟨?_,((C.last_iff T g hb).mp hlast.symm).2⟩
    rw [hlast,← C.lifted,h]
  · rintro ⟨he,hn⟩
    have hl := (C.last_iff T g hb).mpr ⟨he.le.trans (lift_le V),hn⟩
    apply lift_injective
    rw [C.lifted,hl,he]

variable [hp : Fact p.Prime]

include C in
theorem bound {V : Subgroup T} (hv : Supported V (Letter n) p) : height p V ≤ d := by
  by_contra! h
  exact C.maximal ((pow_dvd_pow p h).trans (order_dvd (lift_supported.mpr hv) (lift_height p V)))

/-- The unnormalised mass at a single actual subgroup. -/
theorem mass (hn : 1 ≤ n) {V : Subgroup T} (hv : Supported V (Letter n) p)
    {w : Subgroup T → ℕ} (h : Triangular p (Letter n) w (localSize p n)) :
    (univ.filter (fun g => C.observed T g = V)).card =
      n * (w V * size p (height p V)) := by
  let b := height p V
  have hb : b ≤ d := C.bound T hv
  rcases hb.eq_or_lt with ht | ht
  · have he : (univ.filter (fun g => C.observed T g = V)) =
        transporter (C.term d) (liftSub V) := by
      ext g
      rw [mem_filter, C.observed_iff T g le_rfl ht, mem_transporter]
      simp
    rw [he, show height p V = d from ht]
    exact terminal_mass hn (C.good d le_rfl) (C.level d le_rfl) C.maximal hv ht h
  · have he : (univ.filter (fun g => C.observed T g = V)) =
        stops (C.term b) (C.term (b+1)) V := by
      ext g
      rw [mem_filter, C.observed_iff T g ht.le rfl, mem_stops]
      simp [ht]
    rw [he]
    exact stop_mass hn (C.good _ ht) (C.mono (Nat.le_succ b) ht)
      (C.level b ht.le) (C.level _ ht) hv rfl h

end Chain

end
end CommutingLifts.LieVertices.Counting
