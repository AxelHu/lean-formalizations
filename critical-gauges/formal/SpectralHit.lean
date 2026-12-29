import SpectralJoint

/-! Closed balls meet a closed relation on a Borel set of parameters
when the choice space is compact. Choose the first successful center
from a dense sequence. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace Critical.Selected.Spectral.Choice

variable {X P R : Type*} [MeasurableSpace X] [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P]
    [MetricSpace R] [CompactSpace R] [Nonempty R]
    [MeasurableSpace R] [BorelSpace R]
    {u : X → P} {G : Set (P × R)}


def Near (G : Set (P × R)) (p : P) (y : R) (r : ℝ) :=
  ∃ v : R, (p,v) ∈ G ∧ dist v y ≤ r

omit [MeasurableSpace R] [BorelSpace R] [Nonempty R] in
theorem near_measurable (cl : IsClosed G) (mu : Measurable u) (v : R) (r : ℝ) :
    MeasurableSet {x | Near G (u x) v r} := by
  have h := isClosedMap_fst_of_compactSpace _ (cl.inter
    ((isClosed_closedBall (x := v) (ε := r)).preimage continuous_snd))
  have eq : {x | Near G (u x) v r} = u ⁻¹' (Prod.fst '' (G ∩ Prod.snd ⁻¹' closedBall v r)) := by
    ext x
    constructor
    · rintro ⟨y,m,d⟩
      exact ⟨(u x,y),⟨m,mem_closedBall.mpr d⟩,rfl⟩
    rintro ⟨⟨p,y⟩,⟨m,d⟩,e⟩
    change p = u x at e
    subst p
    exact ⟨y,m,mem_closedBall.mp d⟩
  rw [eq]
  exact h.measurableSet.preimage mu

open TopologicalSpace

omit [BorelSpace R] in
theorem first (H : X → R → Prop) (m : ∀ v, MeasurableSet {x | H x v})
    (ok : ∀ x, ∃ j : ℕ, H x (denseSeq R j)) :
    ∃ f : X → R, Measurable f ∧ ∀ x, H x (f x) := by
  classical
  let pick x := Nat.find (ok x)
  have mp : Measurable pick := measurable_find ok (fun i => m (denseSeq R i))
  exact ⟨denseSeq R ∘ pick,(measurable_of_countable _).comp mp,fun x => Nat.find_spec (ok x)⟩

def radius (n : ℕ) := ((1:ℝ)/2)^n

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

omit [BorelSpace R] in
theorem initial (cl : IsClosed G) (mu : Measurable u) (full : ∀ x, ∃ v, (u x,v) ∈ G) :
    ∃ f : X → R, Measurable f ∧ ∀ x, Near G (u x) (f x) (radius 0) := by
  apply first (fun x y => Near G (u x) y (radius 0)) (fun y => near_measurable cl mu y _)
  intro x
  obtain ⟨v,hv⟩ := full x
  obtain ⟨i,hi⟩ := denseRange_iff.mp (denseRange_denseSeq R) v _ (radius_pos 0)
  exact ⟨i,v,hv,hi.le⟩

theorem advance (cl : IsClosed G) (mu : Measurable u) (n : ℕ) (f : X → R)
    (mf : Measurable f) (o : ∀ x, Near G (u x) (f x) (radius n)) :
    ∃ g : X → R, Measurable g ∧ ∀ x,
      Near G (u x) (g x) (radius (n+1)) ∧ dist (f x) (g x) ≤ 2 * radius n := by
  apply first (fun x y => Near G (u x) y (radius (n+1)) ∧ dist (f x) y ≤ 2 * radius n)
  · intro y
    exact (near_measurable cl mu y _).inter
      (measurableSet_le (mf.dist measurable_const) measurable_const)
  intro x
  obtain ⟨v,hv,d⟩ := o x
  obtain ⟨i,hi⟩ := denseRange_iff.mp (denseRange_denseSeq R) v _ (radius_pos (n+1))
  refine ⟨i,⟨v,hv,hi.le⟩, (dist_triangle _ v _).trans ?_⟩
  rw [dist_comm _ v]
  rw [radius,pow_succ] at hi
  have pos := radius_pos n
  unfold radius at d pos ⊢
  linarith only [d,hi,pos]

end Critical.Selected.Spectral.Choice
end
