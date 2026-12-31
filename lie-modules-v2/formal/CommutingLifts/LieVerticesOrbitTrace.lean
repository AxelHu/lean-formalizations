module
public import CommutingLifts.LieVerticesComplement

/-!
# From a sum of lower traces to an actual proper subgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

variable {G A X : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
    [MulAction G X] {w : X → A} {P Q : Subgroup G}

theorem Family.orbit_transfer (h : Family G w) (x : X) [Fintype (orbit G x)] :
    ∃ y : invariantRing (stabilizer G x) A, y.val = w x ∧
      (transfer (stabilizer G x) y).val = ∑ z : orbit G x, w z.val := by
  let y : invariantRing (stabilizer G x) A := ⟨w x, by
    intro g
    rw [Subgroup.smul_def, ← h, mem_stabilizer_iff.mp g.property]⟩
  refine ⟨y, rfl, ?_⟩
  rw [← (orbitEquivQuotientStabilizer G x).symm.sum_comp (fun z => w z.val)]
  apply sum_congr rfl
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [translates_mk, orbitEquivQuotientStabilizer_symm_apply, h]

variable {e : invariantRing G A}

/-- A primitive corner selects a single orbit. Its representative may be chosen
in any prescribed cross-section (which need not be a transversal). -/
theorem Primitive.select_orbit [StablePowers A] [Fintype X] (he : Primitive e)
    (hw : Family G w) (hs : ∑ x, w x = e.val) (b : X → Prop)
    (hb : ∀ x, ∃ g : G, b (g • x)) :
    ∃ x, b x ∧ w x ≠ 0 ∧ Traced (stabilizer G x) e := by
  let Ω := orbitRel.Quotient G X
  let : Fintype Ω := Fintype.ofFinite _
  choose g hg using hb
  let r (a : Ω) := g a.out • a.out
  have hor (a : Ω) : orbit G (r a) = a.orbit :=
    (orbit_eq_iff.mpr (mem_orbit _ _)).trans
      (orbitRel.Quotient.orbit_eq_orbit_out a Quotient.out_eq').symm
  choose y hy ht using fun a : Ω => hw.orbit_transfer (r a)
  let u (a : Ω) := transfer (stabilizer G (r a)) (y a)
  have hu : ∑ a, u a = e := by
    apply Subtype.ext
    rw [← hs, ← (selfEquivSigmaOrbits' G X).symm.sum_comp w, Fintype.sum_sigma]
    change (invariantRing G A).subtype (∑ a, u a) = _
    rw [map_sum]
    apply sum_congr rfl
    intro a _
    refine (ht a).trans ?_
    exact (Set.equivOfEq (hor a)).sum_comp (fun z => w z.val)
  obtain ⟨a, _, v, hv⟩ := he.find_factor univ (fun a => e * u a * e)
    (fun a => Inside.sandwich he.idem _) (by rw [← sum_mul, ← mul_sum, hu, he.idem.eq, he.idem.eq])
  refine ⟨r a, hg _, ?_, ?_⟩
  · intro h0
    have hy0 : y a = 0 := Subtype.ext ((hy a).trans h0)
    have hu0 : u a = 0 := by
      apply Subtype.ext
      change ∑ q : G ⧸ stabilizer G (r a), rep q • (y a).val = 0
      rw [hy0]
      exact sum_eq_zero fun q _ => (smul_zero (rep q) : rep q • (0 : A) = 0)
    exact he.nonzero (by rw [← hv, hu0, mul_zero, zero_mul, mul_zero])
  · have h : Traced (stabilizer G (r a)) (u a) := ⟨y a, rfl⟩
    exact hv ▸ (((h.left e).right e).left v)

theorem no_fixed_proper (h : Q < P) (q : G ⧸ Q) : q ∉ fixedPoints P (G ⧸ Q) := by
  intro hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hm (p : P) : g⁻¹ * p.val * g ∈ Q := by
    rw [mul_assoc]
    apply QuotientGroup.eq.mp
    exact (hq p).symm
  let f (p : P) : Q := ⟨_, hm p⟩
  have hf : Function.Injective f :=
    fun x y hxy => Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val hxy)))
  exact (Subgroup.card_lt_of_lt h).not_ge (Nat.card_le_card_of_injective f hf)

theorem Primitive.lower_one [StablePowers A] (he : Primitive e) (hl : Lower P e) :
    ∃ H : Subgroup G, H < P ∧ Traced H e := by
  obtain ⟨X, instX, actX, w, hw, h0, hs⟩ := hl
  obtain ⟨⟨q,x⟩, hq, hn, ht⟩ := he.select_orbit hw hs
    (fun z => z.1 = ((1 : G) : G ⧸ P)) (by
      rintro ⟨q, x⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g⁻¹, congrArg (QuotientGroup.mk (s := P)) (inv_mul_cancel g)⟩)
  change q = _ at hq
  subst q
  refine ⟨_, ⟨?_, ?_⟩, ht⟩
  · intro g hg
    have h : ((1 : G) : G ⧸ P) = ((g * 1 : G) : G ⧸ P) :=
      (congrArg Prod.fst (mem_stabilizer_iff.mp hg)).symm
    simpa only [inv_one, one_mul, mul_one] using QuotientGroup.eq.mp h
  · intro h
    exact hn (h0 _ (fun p => mem_stabilizer_iff.mp (h p.property)))

theorem Primitive.vertex_minimal [StablePowers A] (he : Primitive e) :
    AtVertex P e ↔ Traced P e ∧ ∀ Q : Subgroup G, Q < P → ¬ Traced Q e := by
  constructor
  · intro hv
    exact ⟨hv.1, fun Q h ht => hv.nonzero he.idem (killed_transfer Q (no_fixed_proper h) ht)⟩
  · rintro ⟨ht, hm⟩
    refine ⟨ht, fun hl => ?_⟩
    obtain ⟨Q,h,hq⟩ := he.lower_one hl
    exact hm Q h hq

end LieVertices

end
end CommutingLifts
