module
public import CommutingLifts.LieVerticesCorrespondence

/-!
# Exhausting the projective part with multiplicity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

variable {B : Type*} [Ring B] {z x : B} {ι : Type*}

theorem geometric {z x : B} (h : Inside z x) (m : ℕ) :
    (∑ j ∈ range (m+1), x^j) * (z - x) = z - x^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, add_mul, ih, mul_sub, (h.power m).2,
      sub_add_sub_cancel, ← pow_succ]

theorem Primitive.find_factor [StablePowers B] (hz : Primitive z) (s : Finset ι)
    (f : ι → B) (hc : ∀ i, Inside z (f i)) (hs : ∑ i ∈ s, f i = z) :
    ∃ i ∈ s, ∃ v : B, v * f i = z := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [sum_empty] at hs
    exact (hz.nonzero hs.symm).elim
  | @insert i s hi ih =>
    rcases hz.alternative (hc i) with ⟨m, hn⟩ | ⟨v, hv⟩
    · let u := (∑ j ∈ range (m+1), f i ^ j)
      have hu : u * (z - f i) = z := by unfold u; rw [geometric (hc i), hn, sub_zero]
      have hsum : ∑ j ∈ s, z * u * f j = z := by
        rw [sum_insert hi, add_comm] at hs
        rw [← mul_sum, eq_sub_iff_add_eq.mpr hs, mul_assoc, hu, hz.idem.eq]
      have inside (j) : Inside z (z * u * f j) := by
        exact ⟨by rw [← mul_assoc, ← mul_assoc, hz.idem.eq], by rw [mul_assoc, (hc j).2]⟩
      obtain ⟨j, hj, v, hv⟩ := ih _ inside hsum
      exact ⟨j, mem_insert_of_mem hj, v * (z * u), by rw [mul_assoc, hv]⟩
    · exact ⟨i, mem_insert_self _ _, v, hv⟩

theorem projector_in_factor {p z : B} (hp : IsIdempotentElem p) (hz : IsIdempotentElem z)
    (hne : z ≠ 0) {v : B} (h : v * (z * p * z) = z) :
    ∃ x y, x * y = z ∧ Inside p (y * x) ∧ IsIdempotentElem (y * x) ∧ y * x ≠ 0 ∧ y * z = y := by
  let x := v * z * p
  let y := p * z
  have hxy : x * y = z := by
    unfold x y
    rw [← mul_assoc, mul_assoc _ p p, hp.eq]
    simpa only [mul_assoc] using h
  have hy : y * z = y := by unfold y; rw [mul_assoc, hz.eq]
  have hp' : p * y = y := by unfold y; rw [← mul_assoc, hp.eq]
  have hx : x * p = x := by unfold x; rw [mul_assoc, hp.eq]
  refine ⟨x, y, hxy, ⟨by rw [← mul_assoc, hp'], by rw [mul_assoc, hx]⟩, ?_, ?_, hy⟩
  · change y * x * (y * x) = _
    rw [← mul_assoc, mul_assoc y x y, hxy, hy]
  · intro h0
    have h1 : z * z = 0 := by
      rw [← hxy, ← mul_assoc, mul_assoc x y x, h0, mul_zero, zero_mul]
    exact hne (hz.eq.symm.trans h1)

variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
  {P : Subgroup G} [StablePowers A]

/-- One can use a subfamily (e.g. the discarded projectors) without
assuming pairwise orthogonality in the existence statement. -/
theorem hit_global (e : ι → invariantRing G A) (s : Finset ι)
    (hp : ∀ i ∈ s, Primitive (e i)) {z : localRing P A}
    (hz : Primitive z) (hj : InNorm z)
    (h : z * (∑ i ∈ s, localize P (e i)) * z = z) :
    ∃ i ∈ s, AtVertex P (e i) ∧ Same z (localize P (e i)) := by
  let f (i : ι) := z * localize P (e i) * z
  have hsum : ∑ i ∈ s, f i = z := by simpa only [f, mul_sum, sum_mul] using h
  obtain ⟨i, hi, v, hv⟩ := hz.find_factor s f (fun _ => Inside.sandwich hz.idem _) hsum
  have hi' : IsIdempotentElem (localize P (e i)) := by
    show localize P (e i) * localize P (e i) = _
    rw [← map_mul, (hp i hi).idem.eq]
  obtain ⟨x, y, hxy, hsub, hid, hne, hy⟩ := projector_in_factor hi' hz.idem hz.nonzero hv
  have hnorm : InNorm (y * x) := by
    have hh := (hj.left y).right x
    rwa [hy] at hh
  obtain ⟨hvert, heq⟩ := vertex_of_projector (hp i hi) hsub hid hne hnorm
  exact ⟨i, hi, hvert, x, y, hxy, heq.symm⟩

theorem every_local_class [Fintype ι] (e : ι → invariantRing G A)
    (hp : ∀ i, Primitive (e i)) (hsum : ∑ i, e i = 1) {z : localRing P A}
    (hz : Primitive z) (hj : InNorm z) :
    ∃ i, AtVertex P (e i) ∧ Same z (localize P (e i)) := by
  obtain ⟨i, _, hv⟩ := hit_global e univ (fun i _ => hp i) hz hj
    (by rw [← map_sum, hsum, map_one, mul_one, hz.idem.eq])
  exact ⟨i, hv⟩

theorem no_projective_remainder (e : ι → invariantRing G A) (s : Finset ι)
    (hp : ∀ i ∈ s, Primitive (e i)) (hoff : ∀ i ∈ s, ¬AtVertex P (e i))
    {z : localRing P A} (hz : Primitive z) (hj : InNorm z)
    (h : Inside (∑ i ∈ s, localize P (e i)) z) : False := by
  obtain ⟨i, hi, hv, _⟩ := hit_global e s hp hz hj (by rw [h.2, hz.idem.eq])
  exact hoff i hi hv

theorem class_indices [Fintype ι] (e : ι → invariantRing G A)
    (hp : ∀ i, Primitive (e i)) {u : invariantRing G A}
    (hu : Primitive u) (hv : AtVertex P u) :
    {i ∈ (univ : Finset ι) | AtVertex P (e i) ∧ Same (e i) u} =
      {i ∈ (univ : Finset ι) | AtVertex P (e i) ∧ Same (localize P (e i)) (localize P u)} := by
  apply Finset.ext
  intro i
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr_right fun hi => (local_same_iff (hp i) hu hi hv).symm

omit [StablePowers A] in
theorem localized_orthogonal (e : ι → invariantRing G A)
    (h : ∀ i j, i ≠ j → e i * e j = 0) (i j : ι) (hne : i ≠ j) :
    localize P (e i) * localize P (e j) = 0 := by
  rw [← map_mul, h i j hne, map_zero]

end LieVertices

end
end CommutingLifts
