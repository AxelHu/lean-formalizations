import SharpCompression

/-!
## The moment and support hypotheses for a single diagonal action

The random matrix is evaluated on the actual first-return word. Every
primitive support word occurs in the topological support, all longer
loops are finite products, and the one-letter logarithmic moment bounds
hold in both directions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G V J : Type*} [TopologicalSpace I] [MeasurableSpace I]
  [Group G] {p : Measure I} {q : I → G} {m : I → ℝ}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {T : Loop p q → V →L[ℝ] V}

omit [TopologicalSpace I] [MeasurableSpace I] in
theorem toll_prefix (m : I → ℝ) (u : ℕ → I) (n : ℕ) :
    toll m (readWord u n) = ∑ i ∈ range n, m (u i) := by
  induction n generalizing u with
  | zero => simp [readWord,toll]
  | succ n ih =>
    rw [read_more,sum_range_succ',add_comm,← ih (fun i => u (i+1))]
    simp [toll]

theorem Second.controlled {W : J → Type*} [∀ j, NormedAddCommGroup (W j)]
    [∀ j, NormedSpace ℝ (W j)] [∀ j, Nontrivial (W j)]
    {A : ∀ j, I → W j →L[ℝ] W j} (s : Second p A m) (q : I → G) (j : J) :
    Controlled m (grouped p q A j) := by
  refine ⟨0,fun u => ?_⟩
  rw [add_zero]
  exact controlled_word (A := A j) (fun i => ⟨s.inj j i,s.up j i,s.inv j i⟩) u.val

variable [SecondCountableTopology I] [BorelSpace I] [IsProbabilityMeasure p]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]

theorem Trace.actual (h : Trace T) (hq : Continuous q) :
    ∀ᵐ x ∂iid p, h.signal x = T (readLoop p hq x) := by
  filter_upwards [loop_ae hq p] with x hx
  rw [readLoop,dif_pos hx]
  exact h.on_word _ _ _ hx.choose_spec.symm

theorem Trace.second (h : Trace T) (hq : Continuous q)
    (hm : Measurable m) (sq : Integrable (fun i => m i ^ 2) p)
    (ctrl : Controlled m T) :
    ∃ b : (ℕ → I) → ℝ, Measurable b ∧ Integrable (fun u => (b u)^2) (iid p) ∧
      ∀ᵐ u ∂iid p, TwoSided (h.signal u) (b u) := by
  obtain ⟨C,up⟩ := ctrl
  let B := stopped m (firstReturn q)
  have mb : Measurable B := measurable_stopped hm (measurable_return hq)
  refine ⟨fun u => B u + C, mb.add measurable_const,?_,?_⟩
  · have ib : Integrable (fun u => (B u)^2) (iid p) := return_square hq p hm sq
    have dom := (ib.const_mul 2).add (integrable_const (2*C^2))
    apply dom.mono' ((mb.add measurable_const).pow_const 2).aestronglyMeasurable
    filter_upwards with u
    change ‖(B u + C)^2‖ ≤ 2 * (B u)^2 + 2*C^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (B u - C)]
  · filter_upwards [loop_ae hq p] with x hx
    obtain ⟨u,hu⟩ := hx
    rw [signal,h.on_word _ _ _ hu.symm]
    have b := up u
    rw [hu,toll_prefix] at b
    exact b

variable [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]

/-- These support statements use the ambient space of endomorphisms.
The semigroup of invertible primitive images is already strongly
irreducible. The larger ambient support need not consist of units. -/
structure Prepared (hq : Continuous q) (T : Loop p q → V →L[ℝ] V)
    (g : (ℕ → I) → V →L[ℝ] V) : Prop where
  read : Reading q g
  actual : ∀ᵐ x ∂iid p, g x = T (readLoop p hq x)
  moments : ∃ b : (ℕ → I) → ℝ, Measurable b ∧ Integrable (fun u => (b u)^2) (iid p) ∧
    ∀ᵐ u ∂iid p, TwoSided (g u) (b u)
  primitive : Strong (fun u : {w : Loop p q // Primitive w} => T u.val)
  invertible : ∀ u, Function.Injective (T u)
  visible : ∀ u, Primitive u → T u ∈ ((iid p).map g).support
  generated : ∀ u, T u ∈ Submonoid.closure {A | ∃ w, Primitive w ∧ A = T w}
  strong : Strong (fun x : ((iid p).map g).support => x.val)

theorem Trace.prepare (h : Trace T) (hq : Continuous q)
    (hm : Measurable m) (sq : Integrable (fun i => m i ^ 2) p)
    (ctrl : Controlled m T) (strong : Strong T) :
    Prepared hq T h.signal where
  read := h.reading hq
  actual := h.actual hq
  moments := h.second hq hm sq ctrl
  primitive := h.append.strong strong fun u hu => ⟨⟨u,hu⟩,rfl⟩
  invertible := fun u => (ctrl.choose_spec u).inj
  visible := h.in_support hq
  generated := h.append.generated fun u hu => ⟨u,hu,rfl⟩
  strong := h.strong_support hq strong

end FlagRecovery.Barrier.Passage.Sharp
end
