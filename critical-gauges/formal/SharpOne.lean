import SharpJoint

/-!
## One matrix coordinate

The word conditions are formulated in the topological support of the
original single-letter law. The complex spectral radius uses any basis.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : I → V →L[ℝ] V} {κ : ℝ}

theorem norm_zero {u : ℕ → I} (pos : 0 < κ)
    (val : logLower T u = ((-κ : ℝ) : EReal)) : normLower T u = 0 := by
  have f : logLower T u < ((-κ/2 : ℝ) : EReal) := by
    rw [val]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  unfold logLower at f
  have many := frequently_lt_of_liminf_lt (h := f)
  apply le_antisymm _ bot_le
  by_contra! bad
  obtain ⟨r,_,pr,small⟩ := ENNReal.lt_iff_exists_real_btwn.mp bad
  apply small.not_ge
  apply liminf_le_of_frequently_le'
  have lt := scale_top.atTop_mul_const_of_neg
    (mul_neg_of_neg_of_pos (by linarith : -κ/2 < 0) ln_two)
  refine (many.and_eventually (scale_pos.and (lt.eventually_lt_atBot (Real.log r)))).mono ?_
  rintro n ⟨hn,pn,lo⟩
  have b := EReal.coe_lt_coe_iff.mp hn
  rw [Real.logb, div_lt_iff₀ pn, div_lt_iff₀ ln_two] at b
  apply ENNReal.ofReal_le_ofReal
  by_contra! big
  have opposite := Real.log_lt_log (ENNReal.ofReal_pos.mp pr) big
  exact opposite.not_ge (b.le.trans (by linarith only [lo]))

def singletonMatrix (T : I → V →L[ℝ] V) :
    ∀ j : Unit, I → (fun _ : Unit => V) j →L[ℝ] (fun _ : Unit => V) j := fun _ => T

def singletonCost : Unit → Unit → ℝ := fun _ _ => 1

theorem singleton_value (T : I → V →L[ℝ] V) (u : List I) :
    binaryCost (V := fun _ => V) (singletonMatrix T) singletonCost u =
      Real.logb 2 ‖prodOp T u‖ := by
  simp [binaryCost,jointCost,singletonMatrix,singletonCost,logOp,height,Real.logb]

variable [TopologicalSpace I] [MeasurableSpace I] {p : Measure I}
  [Nontrivial V] [Fintype ι] [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ V]
  (b : Module.Basis ι ℝ V)

def Contracting (p : Measure I) (T : I → V →L[ℝ] V) :=
  ∃ u : List I, u ≠ [] ∧ (∀ i ∈ u, i ∈ p.support) ∧ ‖prodOp T u‖ < 1

def Spectral (p : Measure I) (T : I → V →L[ℝ] V) :=
  ∃ u : List I, u ≠ [] ∧ (∀ i ∈ u, i ∈ p.support) ∧
    spectralRadius ℂ (complexMatrix b (prodOp T u)) < 1

theorem support_powers : Contracting p T ↔ Spectral b p T := by
  constructor
  · rintro ⟨u,ne,supp,lt⟩
    exact ⟨u,ne,supp,(complex_small_power b _).mpr ⟨1,one_pos,by rwa [pow_one]⟩⟩
  · rintro ⟨u,_,supp,lt⟩
    obtain ⟨n,_,hn⟩ := (complex_small_power b _).mp lt
    rw [← prod_copies] at hn
    refine ⟨_,small_word_nonempty hn,?_,hn⟩
    intro i hi
    obtain ⟨v,hv,hvi⟩ := List.mem_flatten.mp hi
    exact supp _ ((List.mem_replicate.mp hv).2 ▸ hvi)

variable [IsProbabilityMeasure p] [SecondCountableTopology I]

structure One (p : Measure I) [IsProbabilityMeasure p] (T : I → V →L[ℝ] V) (κ : ℝ) : Prop where
  nonneg : 0 ≤ κ
  exact_value : ∀ᵐ u ∂iid p, logLower T u = ((-κ : ℝ) : EReal)
  norms : 0 < κ ↔ ∀ᵐ u ∂iid p, normLower T u = 0
  word : 0 < κ ↔ Contracting p T
  spectral : 0 < κ ↔ Spectral b p T

theorem one (inj : ∀ i, Function.Injective (T i))
    (h : Simultaneous p (V := fun _ : Unit => V) (singletonMatrix T) singletonCost κ) :
    One b p T κ := by
  have eq : ∀ᵐ u ∂iid p, logLower T u = ((-κ : ℝ) : EReal) := by
    simpa only [logLower,singleton_value] using h.exact_value
  have word : 0 < κ ↔ Contracting p T := by
    rw [h.positive]
    unfold Strict
    simp_rw [singleton_value,Real.logb,div_lt_iff₀ ln_two,zero_mul]
    have log (u : List I) : Real.log ‖prodOp T u‖ < 0 ↔ ‖prodOp T u‖ < 1 := by
      rw [← Real.log_one,Real.log_lt_log_iff (norm_pos_iff.mpr
        (inj_nonzero (prod_inj inj _))) zero_lt_one]
    simp_rw [log]
    rfl
  refine ⟨h.nonneg,eq,⟨fun pos => eq.mono fun _ e => norm_zero pos e,?_⟩,word,
    word.trans (support_powers b)⟩
  intro zero
  obtain ⟨u,hu,supp⟩ := (zero.and (typical_support (MeasurePreserving.id (iid p)))).exists
  have lt : normLower T u < 1 := hu.trans_lt zero_lt_one
  unfold normLower at lt
  obtain ⟨n,hn⟩ := (frequently_lt_of_liminf_lt (h := lt)).exists
  have small := ENNReal.ofReal_lt_one.mp hn
  exact word.mpr ⟨_,small_word_nonempty small,supp n,small⟩

end FlagRecovery.Barrier.Passage.Sharp
end
