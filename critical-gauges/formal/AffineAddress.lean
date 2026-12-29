import AffineConverge

/-! The almost sure series has a measurable version which intertwines
all prefixes and all tails on a single full set. -/
noncomputable section
open MeasureTheory Filter Topology
open FlagRecovery.Barrier FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Address
namespace Critical.Selected

variable {I : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → E →L[ℝ] E) (b : I → E)

def walkPoint := partialPoint (affine (fun i => (D i).toLinearMap) b)

theorem address_split (x : ℕ → I) (n m : ℕ) :
    walkPoint D b (n+m) x =
      cylinder D (readWord x n) (walkPoint D b m (fun i => x (n+i))) +
        walkPoint D b n x := by
  induction n generalizing x with
  | zero => simp [walkPoint,partialPoint,readWord,Passage.cylinder]
  | succ n ih =>
    let y := fun i => x (i+1)
    have w : readWord x (n+1) = x 0 :: readWord y n := by
      rw [readWord,List.ofFn_succ]; rfl
    have tail : (fun i => y (n+i)) = (fun i => x (n+1+i)) := by
      funext i; unfold y; congr 1; omega
    rw [Nat.succ_add,w]
    change D (x 0) (walkPoint D b (n+m) y) + b (x 0) =
      D (x 0) (cylinder D (readWord y n) _) + (D (x 0) (walkPoint D b n y) + b (x 0))
    rw [ih,tail,map_add,add_assoc]

variable [MeasurableSpace I] [MeasurableSpace E] [BorelSpace E]
    {p : Measure I} [IsProbabilityMeasure p]

omit [BorelSpace E] in
theorem measurable_walk (mf : Measurable (fun y : I × E => D y.1 y.2 + b y.1)) (n : ℕ) :
    Measurable (walkPoint D b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have tail : Measurable (fun x : ℕ → I => fun i => x (i+1)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    exact mf.comp ((measurable_pi_apply 0).prodMk (ih.comp tail))

theorem measurable_address (mf : Measurable (fun y : I × E => D y.1 y.2 + b y.1))
    (ok : Converges p D b) :
    ∃ X : (ℕ → I) → E, Measurable X ∧
      (∀ᵐ t ∂stream p, Tendsto (fun n => walkPoint D b n t) atTop (𝓝 (X t))) ∧
      ∀ᵐ t ∂stream p, ∀ n, X t =
        cylinder D (readWord t n) (X (fun i => t (n+i))) + walkPoint D b n t := by
  let C := coded (affine (fun i => (D i).toLinearMap) b)
  have am : AEMeasurable C (stream p) :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n =>
      (measurable_walk D b mf n).aemeasurable) ok
  let X := am.mk C
  have lim : ∀ᵐ t ∂stream p, Tendsto (fun n => walkPoint D b n t) atTop (𝓝 (X t)) := by
    filter_upwards [am.ae_eq_mk,show ∀ᵐ t ∂stream p,
      Tendsto (fun n => walkPoint D b n t) atTop (𝓝 (C t)) from ok] with t eq h
    rw [eq] at h
    exact h
  refine ⟨X,am.measurable_mk,lim,ae_all_iff.mpr fun n => ?_⟩
  have ht := (fresh_law (MeasurePreserving.id (stream p)) n).quasiMeasurePreserving.ae lim
  filter_upwards [lim,ht] with t lt h
  have a := lt.comp (show Tendsto (fun m : ℕ => n+m) atTop atTop from
    tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id)
  have u := (((Passage.cylinder D (readWord t n)).continuous.tendsto _).comp h).add_const
    (walkPoint D b n t)
  exact tendsto_nhds_unique a (u.congr fun m => (address_split D b t n m).symm)

end Critical.Selected
