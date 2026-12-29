import SharpProximal
import SharpQuotient

/-!
## From the simple flag to the paired martingales

Only primitive support words are used to establish the semigroup
hypothesis of the reduction theorem. Their positive products suffice
for the comparison along arbitrary lists of returns.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

universe u v

variable {I : Type v} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DiscreteTopology G] [Finite G] [TopologicalSpace I] [MeasurableSpace I]
  [SecondCountableTopology I] [BorelSpace I] {p : Measure I} [IsProbabilityMeasure p]
  {q : I → G} {m : I → ℝ}
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
  [FiniteDimensional ℝ V] {T : Loop p q → V →L[ℝ] V}

theorem Prepared.paired [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {hq : Continuous q} (a : Prepared hq T (T ∘ readLoop p hq))
    (ref : References.{u,v,v} (iid p)) :
    ∃ B B', Tape.Twins (iid p) (readLoop p hq) T B B' := by
  let S : Set (V →L[ℝ] V) := {A | ∃ w, Primitive w ∧ A = T w}
  have strong : Strong (fun B : S => B.val) := by
    intro F fin proper inv
    exact a.primitive F fin proper (fun w => inv ⟨T w.val,w.val,w.property,rfl⟩)
  have sub : S ⊆ supportUnits (iid p) (T ∘ readLoop p hq) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨a.visible w hw,a.invertible w⟩
  obtain ⟨X,group,inner,nontriv,fin,meas,borel,P,r,C,pr,mP,sip,cmp,bound⟩ :=
    ref.reduction _ (readLoop p hq) V T a.read.measurable a.invertible S strong sub a.generated
  have moment : MatrixMoment (iid p) (P ∘ readLoop p hq) := by
    obtain ⟨b,mb,ib,ae⟩ := a.moments
    have lp : MemLp b 2 (iid p) := (memLp_two_iff_integrable_sq mb.aestronglyMeasurable).mpr ib
    refine ⟨fun w => (r:ℝ) * b w + C, (lp.const_mul _).add (memLp_const C), ?_⟩
    exact ae.mono fun _ h => bound _ _ h
  exact Tape.proximal_leaf ref (show 0 < (r:ℝ) by exact_mod_cast pr) mP moment sip cmp

theorem SimpleFlag.paired (simple : SimpleFlag T) (trace : Trace T) (control : Controlled m T)
    (hm : Measurable m) (sq : Integrable (fun i => m i ^ 2) p) (hq : Continuous q)
    (ref : References.{u,v,v} (iid p)) :
    ∃ B B', Tape.Twins (iid p) (readLoop p hq) T B B' := by
  induction simple with
  | @tip X _ _ _ _ U strong =>
    letI : MeasurableSpace (X →L[ℝ] X) := borel _
    letI : BorelSpace (X →L[ℝ] X) := ⟨rfl⟩
    exact (trace.ready hq hm sq control strong).paired ref
  | split e _ _ left right =>
    obtain ⟨B,B',l⟩ := left (trace.left e) (control.left e)
    obtain ⟨C,C',r⟩ := right (trace.right e) (control.right e)
    exact ⟨_,_,Tape.Twins.join e l r⟩

end FlagRecovery.Barrier.Passage.Sharp
end
