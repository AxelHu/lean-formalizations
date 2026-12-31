module
public import CommutingLifts.LieVerticesExhaustion

/-!
# A projective corner locally forces a global splitting, independent of the classification
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A] {P : Subgroup G}

/-- Transfer from a group with no fixed coset dies under localization. -/
theorem killed_transfer (H : Subgroup G) (h : ∀ q : G ⧸ H, q ∉ fixedPoints P (G ⧸ H))
    {e : invariantRing G A} (he : Traced H e) : localize P e = 0 := by
  obtain ⟨x, rfl⟩ := he
  apply Subtype.ext
  apply br_zero.mpr
  exact ⟨G ⧸ H, inferInstance, inferInstance, translates x,
    (translates_family x).restrict P, fun q hq => False.elim (h q hq), rfl⟩

theorem killed_projective (hp : P ≠ ⊥) {e : invariantRing G A} (he : Traced ⊥ e) :
    localize P e = 0 := by
  refine killed_transfer ⊥ ?_ he
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  apply hp
  apply le_bot_iff.mp
  intro p h
  have hfix : ((p * g : G) : G ⧸ (⊥ : Subgroup G)) = (g : G ⧸ (⊥ : Subgroup G)) :=
    hq (⟨p,h⟩ : P)
  have hc := QuotientGroup.eq.mp hfix.symm
  rw [Subgroup.mem_bot, inv_mul_eq_one] at hc
  exact Subgroup.mem_bot.mpr (mul_right_cancel (hc.symm.trans (one_mul g).symm))

variable [StablePowers A]

/-- Do not lift the idempotent. Only lift a preimage through the transfer ideal. -/
theorem obstruction {z : localRing P A} (hz : InNorm z) (hi : IsIdempotentElem z)
    (h0 : z ≠ 0) (h1 : z ≠ 1)
    {e : invariantRing G A} (he : localize P e = 1) : ¬ Primitive e := by
  intro h
  obtain ⟨x, _, hx⟩ := (norm_iff_lift _).mp hz
  have hin : Inside (localize P e) z := by rw [he]; exact ⟨one_mul _, mul_one _⟩
  exact h1 ((h.corner_image (localize P) hin hi h0 hx).trans he)

/-- No decomposition into a projective part and at most one primitive part. -/
theorem obstruction_pf (hp : P ≠ ⊥) {z : localRing P A} (hz : InNorm z)
    (hi : IsIdempotentElem z) (h0 : z ≠ 0) (h1 : z ≠ 1)
    {e a : invariantRing G A} (hsum : e + a = 1) (ha : Traced ⊥ a) :
    e ≠ 0 ∧ ¬ Primitive e := by
  have he := congrArg (localize P) hsum
  rw [map_add, killed_projective hp ha, add_zero, map_one] at he
  refine ⟨?_, obstruction hz hi h0 h1 he⟩
  rintro rfl
  rw [map_zero] at he
  exact h0 (by rw [← mul_one z, ← he, mul_zero])

theorem two_visible (hp : P ≠ ⊥) {z : localRing P A} (hz : InNorm z)
    (hi : IsIdempotentElem z) (h0 : z ≠ 0) (h1 : z ≠ 1)
    {ι : Type*} [Fintype ι] (e : ι → invariantRing G A) (hprim : ∀ i, Primitive (e i))
    (hsum : ∑ i, e i = 1) :
    ∃ i j, i ≠ j ∧ ¬Traced ⊥ (e i) ∧ ¬Traced ⊥ (e j) := by
  have hs : ∑ i, localize P (e i) = 1 := by rw [← map_sum, hsum, map_one]
  have h10 : (1 : localRing P A) ≠ 0 := by
    intro he
    exact h0 (by rw [← mul_one z, he, mul_zero])
  obtain ⟨i, _, hei⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs ▸ h10 : ∑ i, localize P (e i) ≠ 0)
  by_contra hcon
  apply obstruction hz hi h0 h1 _ (hprim i)
  rw [← hs, sum_eq_single_of_mem i (mem_univ _)]
  intro j _ hji
  by_contra hj
  exact hcon ⟨i, j, hji.symm, fun a => hei (killed_projective hp a),
    fun a => hj (killed_projective hp a)⟩

end LieVertices

end
end CommutingLifts
