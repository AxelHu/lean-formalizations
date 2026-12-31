module

public import CommutingLifts.LieVerticesSmallElementary
public import CommutingLifts.LieVerticesSmallCount

/-!
# Exhaustion by representatives of the possible positive ranks

For the actual Lie ideal, the fixed-flag vanishing theorem excludes
nonfree and nonelementary p-groups. Freeness and orbit counting then
force the order to divide the degree. Thus one free elementary
abelian representative at each positive rank exhausts the possible
nonprojective vertices, up to conjugacy.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Flags.Partition Representatives Selected

variable {K ι : Type} [Field K] [Fintype ι] {n p d m : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
theorem rank_bound (hp : Nat.Prime p) {a : ℕ}
    (hpm : ¬p ∣ m) (hn : n = p^d * m) (ha : p^a ∣ n) : a ≤ d := by
  by_contra h
  rw [hn] at ha
  have h' := (pow_dvd_pow p (show d+1 ≤ a by omega)).trans ha
  rw [pow_succ] at h'
  exact hpm ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp h')

theorem actual_coverage (D : Parts K (Sn n) (lie K n) ι)
    (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d * m)
    (Q : Fin d → Subgroup (Sn n)) (ho : ∀ i, Nat.card (Q i) = p^(d-i.val))
    (hs : ∀ i, Supported (Q i) (Letter n) p) : Covers D Q p := by
  have hp : p.Prime := Fact.out
  have hpos : 1 ≤ n := hn.symm ▸ Nat.mul_pos (pow_pos hp.pos _) hm
  intro j P hg hb hv
  have he := necessary K hg hpos (D.summandRet j) (D.indecomp j) hv
  obtain ⟨a,ha⟩ := hg.exists_card_eq
  have hlo : 0 < a := by
    have h := Subgroup.card_lt_of_lt (bot_lt_iff_ne_bot.mpr hb)
    by_contra! he'
    rw [ha,show a = 0 by omega,pow_zero] at h
    simp at h
  have hhi := rank_bound hp hpm hn (a := a) (ha ▸ FreeAction.order_divides he)
  let i : Fin d := ⟨d-a,by omega⟩
  have hcard : Nat.card (Q i) = Nat.card P := by
    rw [ho,ha,show d-i.val = a by dsimp [i]; omega]
  exact ⟨i,FreeAction.conjugate (hs i) he hcard⟩

theorem table_from_comparisons (D : Parts K (Sn n) (lie K n) ι)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d * m)
    (Q : Fin d → Subgroup (Sn n)) (ho : ∀ i, Nat.card (Q i) = p^(d-i.val))
    (hs : ∀ i, Supported (Q i) (Letter n) p)
    (hr : ∀ i, Row K (p^i.val * m) (D.Occurs (Q i))) :
    Indecomposable (GroupRing K n) (projectiveFreePart D) ↔ table p n d m :=
  projective_free_table D p hd hm hpm hn Q ho (actual_coverage D hm hpm hn Q ho hs) hr

end
end CommutingLifts.LieVertices.Small
