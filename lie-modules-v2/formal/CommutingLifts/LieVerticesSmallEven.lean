module

public import CommutingLifts.LieVerticesSmallPairs
public import CommutingLifts.LieVerticesSmallComplement

/-!
# Characteristic two in all even degrees at least ten

The row of order two alone suffices to show decomposability
after removing any projective summand. In particular, nothing
about the higher-rank geometric models is needed.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Module

variable (K : Type) [Field K] [CharP K 2] {n : ℕ}

theorem even_norm (hn : 10 ≤ n) (hd : 2 ∣ n) :
    ∃ P : Subgroup (Sn n), P ≠ ⊥ ∧ Nat.card P = 2 ∧
      ∃ u : localRing P (End K (lie K n)), InNorm u ∧ IsIdempotentElem u ∧ u ≠ 0 ∧ u ≠ 1 := by
  obtain ⟨m,hm⟩ := hd
  obtain ⟨P,z,⟨F⟩⟩ := exists_frame (m := m) (by omega) hm
  exact ⟨P,frame_nontrivial F,frame_card F,frame_norm F K (by omega)⟩

theorem even_not_unique (hn : 10 ≤ n) (hd : 2 ∣ n)
    {ι : Type} [Fintype ι] (D : Parts K (Sn n) (lie K n) ι) :
    ∃ i j, i ≠ j ∧ ¬Projective (GroupRing K n) (D.summand i) ∧
      ¬Projective (GroupRing K n) (D.summand j) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  obtain ⟨P,hp,_,u,hu,hi,h₀,h₁⟩ := even_norm K hn hd
  obtain ⟨i,j,hij,hi,hj⟩ := two_visible hp hu hi h₀ h₁ D.p D.prim D.total
  exact ⟨i,j,hij,mt (occurrence_trace D i).mpr hi,mt (occurrence_trace D j).mpr hj⟩

/-- The complement of any projective direct summand is decomposable. -/
theorem even_splits (hn : 10 ≤ n) (hd : 2 ∣ n)
    {U V : Submodule (GroupRing K n) (lie K n)}
    (h : IsCompl U V) (hp : Projective (GroupRing K n) V) :
    Decomposable (GroupRing K n) U := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  obtain ⟨P,hP,_,u,hu,hi,h₀,h₁⟩ := even_norm K hn hd
  let a := Retract.ofCompl h
  let b := Retract.ofCompl h.symm
  have he : a.projector + b.projector = 1 := by
    unfold Retract.projector
    rw [← map_add,show a.proj + b.proj = 1 from Submodule.projection_add_projection_eq_id h,
      map_one]
  obtain ⟨ha,hb⟩ := obstruction_pf hP hu hi h₀ h₁ he (b.projector_projective.mpr hp)
  exact by_contra fun hc => hb (a.projector_primitive.mpr ⟨a.projector_nonzero.mp ha,hc⟩)

theorem even_projective_free_splits (hn : 10 ≤ n) (hd : 2 ∣ n)
    {ι : Type} [Fintype ι] (D : Parts K (Sn n) (lie K n) ι) :
    Decomposable (GroupRing K n) (Selected.projectiveFreePart D) :=
  even_splits K hn hd (Selected.complementary D).symm (Selected.projective D)

end
end CommutingLifts.LieVertices.Small
