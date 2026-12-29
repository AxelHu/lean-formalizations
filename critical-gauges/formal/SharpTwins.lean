import SharpLiterature

/-!
## Matched scalar trees

The two orientations may list their blocks in different orders. We retain
a two-sided relation matching all leaves at the very same drift. No
choice of a basis or a bijection of repeated coordinates is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

universe u v w

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω ≃ᵐ Ω}
  {h : MeasurePreserving θ μ μ} {H G : Past Ω}

structure Matched (h : MeasurePreserving θ μ μ) (H G : Past Ω)
    (B B' : Set (ℝ × Lp ℝ 2 μ)) : Prop where
  forward : ∀ a x, (a,x) ∈ B → ∃ y, (a,y) ∈ B' ∧ Mirrors h H G x y
  backward : ∀ a y, (a,y) ∈ B' → ∃ x, (a,x) ∈ B ∧ Mirrors h H G x y

theorem Mirrors.singleton {x y : Lp ℝ 2 μ} (m : Mirrors h H G x y) (a : ℝ) :
    Matched h H G {(a,x)} {(a,y)} := by
  constructor
  · rintro b z e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp e)
    exact ⟨_,rfl,m⟩
  · rintro b z e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp e)
    exact ⟨_,rfl,m⟩

theorem Matched.join {B B' C C' : Set (ℝ × Lp ℝ 2 μ)}
    (p : Matched h H G B B') (q : Matched h H G C C') :
    Matched h H G (B ∪ C) (C' ∪ B') := by
  constructor
  · rintro a x (hx|hx)
    · obtain ⟨y,e,m⟩ := p.forward _ _ hx
      exact ⟨y,Or.inr e,m⟩
    · obtain ⟨y,e,m⟩ := q.forward _ _ hx
      exact ⟨y,Or.inl e,m⟩
  · rintro a y (hy|hy)
    · obtain ⟨x,e,m⟩ := q.backward _ _ hy
      exact ⟨x,Or.inr e,m⟩
    · obtain ⟨x,e,m⟩ := p.backward _ _ hy
      exact ⟨x,Or.inl e,m⟩

namespace Tape

variable {D : Type v} {U : Type w} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]

structure Twins (ν : Measure D) [IsProbabilityMeasure ν] (d : D → U)
    (T : U → V →L[ℝ] V) (B B' : Set (ℝ × Lp ℝ 2 (Law ν))) : Prop where
  left : ScalarTree (Law ν) shift past (stream shift (now d)) T B
  right : ScalarTree (Law ν) shift.symm future (stream shift.symm (now d)) (transpose ∘ T) B'
  matchings : Matched (shift_law ν) past future B B'

theorem Twins.join {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    [FiniteDimensional ℝ Y] {d : D → U} {B B' C C' : Set (ℝ × Lp ℝ 2 (Law ν))}
    {T : U → V →L[ℝ] V} {R : U → X →L[ℝ] X} {Q : U → Y →L[ℝ] Y}
    (e : Extension T R Q) (l : Twins ν d R B B') (r : Twins ν d Q C C') :
    Twins ν d T (B ∪ C) (C' ∪ B') :=
  ⟨.split e l.left r.left,.split (dualSplit e) r.right l.right,l.matchings.join r.matchings⟩

end Tape
end FlagRecovery.Barrier.Passage.Sharp
end
