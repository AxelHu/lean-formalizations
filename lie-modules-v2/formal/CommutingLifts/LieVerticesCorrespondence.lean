module
public import CommutingLifts.LieVerticesNormalizer

/-!
# Exact Green vertices and projective corners after localization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A] {P : Subgroup G}

variable [Fintype G] {e f : invariantRing G A}

/-- The relative trace passes through P, and not through the family
of subgroups properly below P, up to conjugacy. -/
def AtVertex (P : Subgroup G) (e : invariantRing G A) : Prop := Traced P e ∧ ¬ Lower P e

theorem vertex_iff (he : IsIdempotentElem e) :
    AtVertex P e ↔ Traced P e ∧ localize P e ≠ 0 := by
  have hn : localize P e ≠ 0 ↔ br P (restrict P e) ≠ 0 :=
    not_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [hn]
  exact and_congr_right fun h => exact_vertex he h

theorem AtVertex.in_norm (h : AtVertex P e) : InNorm (localize P e) :=
  (norm_iff_lift _).mpr ⟨e, h.1, rfl⟩

theorem AtVertex.nonzero (h : AtVertex P e) (he : IsIdempotentElem e) :
    localize P e ≠ 0 := ((vertex_iff he).mp h).2

theorem InNorm.sandwich {v : localRing P A} (h : InNorm v) (x y : localRing P A) :
    ∃ a : invariantRing G A, localize P a = v * x * y := by
  obtain ⟨a, _, ha⟩ := (norm_iff_lift _).mp ((h.right x).right y)
  exact ⟨a, ha⟩

omit [Fintype G] in
instance stable_invariant [StablePowers A] : StablePowers (invariantRing G A) :=
  StablePowers.fixed _ (MulSemiringAction.toRingHom G A) (fun _ => Iff.rfl)

instance stable_brauer [StablePowers A] : StablePowers (Brauer P A) :=
  StablePowers.quotient (br P) Ideal.Quotient.mk_surjective

instance stable_local [StablePowers A] : StablePowers (localRing P A) :=
  StablePowers.fixed _ (fun g : NormGroup P => normalAct g) (fun _ => Iff.rfl)

variable [StablePowers A]

theorem local_primitive (he : Primitive e) (hv : AtVertex P e) :
    Primitive (localize P e) := by
  apply he.image _ (hv.nonzero he.idem)
  intro z hz
  obtain ⟨x, _, hx⟩ := (norm_iff_lift _).mp (hv.in_norm.right z)
  exact ⟨x, hx.trans hz.1⟩

theorem local_same_iff (he : Primitive e) (hf : Primitive f)
    (hv : AtVertex P e) (hw : AtVertex P f) :
    Same (localize P e) (localize P f) ↔ Same e f := by
  exact ⟨he.lift_same hf (localize P) (hv.nonzero he.idem) (hw.nonzero hf.idem)
    (fun z => hv.in_norm.sandwich z _) (fun z => hw.in_norm.sandwich z _),
    fun h => h.map _⟩

/-- No projector from another vertex can hide a projective piece locally. -/
theorem vertex_of_projector (he : Primitive e)
    {z : localRing P A} (hi : Inside (localize P e) z)
    (hz : IsIdempotentElem z) (hne : z ≠ 0) (hj : InNorm z) :
    AtVertex P e ∧ localize P e = z := by
  obtain ⟨a, ha, ha'⟩ := (norm_iff_lift z).mp hj
  have hloc : localize P (e * a * e) = z := by
    rw [map_mul, map_mul, ha', hi.1, hi.2]
  obtain ⟨v, hv⟩ := he.inverse_of_image (Inside.sandwich he.idem a) (localize P)
    (by rwa [hloc]) (by rwa [hloc])
  have htr : Traced P e := by
    rw [← hv]
    exact ((ha.left e).right e).left _
  have heq : localize P e = z :=
    (he.corner_image (localize P) hi hz hne ha').symm
  exact ⟨(vertex_iff he.idem).mpr ⟨htr, by rwa [heq]⟩, heq⟩

theorem vertex_iff_projector (he : Primitive e) :
    AtVertex P e ↔ ∃ z : localRing P A, Inside (localize P e) z ∧
      IsIdempotentElem z ∧ z ≠ 0 ∧ InNorm z := by
  constructor
  · intro h
    have hu := local_primitive he h
    exact ⟨_, ⟨hu.idem.eq, hu.idem.eq⟩, hu.idem, hu.nonzero, h.in_norm⟩
  · rintro ⟨z, hi, hz, hn, hj⟩
    exact (vertex_of_projector he hi hz hn hj).1

end LieVertices

end
end CommutingLifts
