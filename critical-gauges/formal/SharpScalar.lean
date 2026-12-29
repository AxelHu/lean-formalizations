import SharpTree
import SharpSpan

/-!
## Stationary flags before orthonormalization

Each leaf contributes just one real martingale difference. The vector
of simultaneous differences is constructed after all coordinates have
been collected, using an orthonormal basis of their joint L² span.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace Finset
namespace FlagRecovery.Barrier.Passage.Sharp

universe u

variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ : Ω ≃ᵐ Ω} {past : Past Ω} {w : Ω → ℕ → D}

/-- At a leaf, P is the proximal representation of a diagonal block T.
The positive multiplier r and the bounded correction ψ are not normalized
away. Return letters can be taken in the support of the return law. -/
inductive ScalarTree (μ : Measure Ω) (θ : Ω ≃ᵐ Ω) (past : Past Ω) (w : Ω → ℕ → D) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
      [FiniteDimensional ℝ V], (D → V →L[ℝ] V) → Set (ℝ × Lp ℝ 2 μ) → Prop where
  | factor {V X : Type u}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [MeasurableSpace X] [BorelSpace X]
      [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]
      [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)]
      {T : D → V →L[ℝ] V} {P : D → X →L[ℝ] X} {a r C K M : ℝ} {z : Lp ℝ 2 μ}
      {H : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → X} {f : ℕ → Ω → X →L[ℝ] ℝ}
      {ψ : Ω → ℕ → ℝ}
      (h : Stationary μ H w P x f)
      (avoid : ∀ v : X, v ≠ 0 → ∀ᵐ g ∂μ.map (f 0), g v ≠ 0)
      (reg : ∀ᵐ g ∂μ.map (f 0),
        (∫⁻ v, ENNReal.ofReal ((Real.log |g v|)^2) ∂μ.map (x 0)) ≤ ENNReal.ofReal M)
      (pr : 0 < r) (compare : ∀ u, |logOp P u - r * logOp T u| ≤ C)
      (diff : Tick past θ z)
      (one : ∀ᵐ ω ∂μ, ∀ i : ℕ, r * (a + z (θ^[i] ω)) =
        Real.log ‖P (w ω i) (x i ω)‖ + ψ ω (i+1) - ψ ω i)
      (bounded : ∀ᵐ ω ∂μ, ∀ i, |ψ ω i| ≤ K) :
      ScalarTree μ θ past w T {(a,z)}
  | split {V X Y : Type u}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] [FiniteDimensional ℝ Y]
      {T : D → V →L[ℝ] V} {R : D → X →L[ℝ] X} {Q : D → Y →L[ℝ] Y}
      {P U : Set (ℝ × Lp ℝ 2 μ)}
      (e : Extension T R Q) (l : ScalarTree μ θ past w R P) (q : ScalarTree μ θ past w Q U) :
      ScalarTree μ θ past w T (P ∪ U)

variable {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
    {T : D → V →L[ℝ] V} {P : Set (ℝ × Lp ℝ 2 μ)}

theorem ScalarTree.ticks (h : ScalarTree μ θ past w T P) :
    P.Finite ∧ ∀ p ∈ P, Tick past θ p.2 := by
  induction h with
  | factor _ _ _ _ _ diff _ _ =>
    exact ⟨Set.finite_singleton _,fun _ hp => Set.mem_singleton_iff.mp hp ▸ diff⟩
  | split _ _ _ r s =>
    exact ⟨r.1.union s.1,fun y hy => hy.elim (r.2 y) (s.2 y)⟩

def liftTo (F : Submodule ℝ (Lp ℝ 2 μ)) (P : Set (ℝ × Lp ℝ 2 μ)) :
    Set (ℝ × F) := {p | (p.1,p.2.val) ∈ P}

theorem lifted_single {F : Submodule ℝ (Lp ℝ 2 μ)} {a : ℝ}
    {z : Lp ℝ 2 μ} (hz : z ∈ F) : liftTo F {(a,z)} = {(a,⟨z,hz⟩)} := by
  ext ⟨b,u⟩
  simp only [liftTo,Set.mem_setOf,Set.mem_singleton_iff,Prod.mk.injEq]
  exact and_congr_right fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

variable {F : Submodule ℝ (Lp ℝ 2 μ)} {d : Ω → F}

theorem ScalarTree.represented (h : ScalarTree μ θ past w T P)
    (law : MeasurePreserving θ μ μ) (ev : Evaluates d)
    (sub : ∀ p ∈ P, p.2 ∈ F) :
    Tree μ (sums d θ) w T (liftTo F P) := by
  induction h with
  | factor h avoid reg pr compare _ one bounded =>
    have hz := sub _ (Set.mem_singleton _)
    rw [lifted_single hz]
    refine Tree.factor h avoid reg pr compare ?_ bounded
    filter_upwards [one,ev.increments law ⟨_,hz⟩] with x hx add
    exact fun i => by rw [add]; exact hx i
  | split e _ _ left right =>
    exact Tree.split e (left (fun _ hp => sub _ (Or.inl hp)))
      (right (fun _ hp => sub _ (Or.inr hp)))

variable {J : Type*} [Finite J]

def jointSpan (B : J → Set (ℝ × Lp ℝ 2 μ)) :=
  Submodule.span ℝ (⋃ j, Prod.snd '' B j)

omit [Finite J] in
theorem in_joint (B : J → Set (ℝ × Lp ℝ 2 μ)) (j : J) (p : ℝ × Lp ℝ 2 μ)
    (hp : p ∈ B j) : p.2 ∈ jointSpan B :=
  Submodule.subset_span (Set.mem_iUnion.mpr ⟨j,p,hp,rfl⟩)

variable {W : J → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    [∀ j, FiniteDimensional ℝ (W j)] [∀ j, Nontrivial (W j)]
    {A : ∀ j, D → W j →L[ℝ] W j} {B : J → Set (ℝ × Lp ℝ 2 μ)}

theorem joint_finite (trees : ∀ j, ScalarTree μ θ past w (A j) (B j)) :
    FiniteDimensional ℝ (jointSpan B) :=
  FiniteDimensional.span_of_finite ℝ
    (Set.finite_iUnion (fun j => (trees j).ticks.1.image Prod.snd))

variable [IsProbabilityMeasure μ]

omit [Finite J] in
theorem joint_ticks (trees : ∀ j, ScalarTree μ θ past w (A j) (B j)) :
    ∀ z : jointSpan B, Tick past θ z.val := by
  apply ticks_span
  intro z hz
  obtain ⟨j,p,hp,rfl⟩ := Set.mem_iUnion.mp hz
  exact (trees j).ticks.2 p hp

end FlagRecovery.Barrier.Passage.Sharp
end
