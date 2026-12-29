import SharpTurn
import SharpErgodic

/-!
## Both oriented clocks on a single two-sided space

The left-product process consumes successive excursions from tapes
0,1,2,... . The transpose process consumes the reversed excursions on
tapes 0,−1,−2,... . Their reconstructed original-letter processes both
have the prescribed iid law. The deterministic speeds agree.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape
open Address

abbrev Space (I : Type*) := ℤ → ℕ → I
variable {I G J : Type*} [Group G] {q : I → G}

def direct (x : Space I) (i : ℕ) := x i
def inverse (q : I → G) (x : Space I) (i : ℕ) := turn q (x (-(i:ℤ)))

def leftPath (q : I → G) := join q ∘ (direct (I := I))
def rightPath (q : I → G) := join q⁻¹ ∘ inverse q

variable [MeasurableSpace I] [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
  (p : Measure I) [IsProbabilityMeasure p]

abbrev spaceLaw := Law (iid p)

omit [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I] in
theorem direct_iid : MeasurePreserving direct (spaceLaw p) (iid (iid p)) :=
  reindex _ (e := fun i : ℕ => (i:ℤ)) (fun _ _ h => Int.ofNat_inj.mp h)

theorem inverse_iid (hq : Continuous q) :
    MeasurePreserving (inverse q) (spaceLaw p) (iid (iid p)) := by
  have e : Function.Injective (fun i : ℕ => -(i:ℤ)) :=
    fun _ _ h => Int.ofNat_inj.mp (neg_injective h)
  have r := (observe (iid p) (J := ℕ) (turn_measurable hq)).comp (reindex (iid p) e)
  rw [(turn_law p hq).map_eq] at r
  exact r

theorem left_law (hq : Continuous q) : MeasurePreserving (leftPath q) (spaceLaw p) (iid p) :=
  (join_law p hq).comp (direct_iid p)

theorem right_law (hq : Continuous q) : MeasurePreserving (rightPath q) (spaceLaw p) (iid p) :=
  (join_law p (show Continuous q⁻¹ from hq.inv)).comp (inverse_iid p hq)

def symbol (hq : Continuous q) (x : Space I) := readLoop p hq (x 0)
def letters (hq : Continuous q) := stream shift (symbol p hq)
def opposite (hq : Continuous q) := stream shift.symm (symbol p hq)

omit [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I] in
theorem inverse_iter (x : ℤ → ℕ → I) (n : ℕ) (i : ℤ) :
    (⇑shift.symm)^[n] x i = x (i-n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    change x (i-n-1) = _
    congr 1
    omega

theorem left_read (hq : Continuous q) :
    ∀ᵐ x ∂spaceLaw p, ∀ n, readings p hq (leftPath q) x n = letters p hq x n := by
  have h : ∀ᵐ u ∂iid (iid p), ∀ i, 0 < firstReturn q (u i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi
      (fun _ : ℕ => iid p) i).quasiMeasurePreserving.ae (returns_ae hq p)
  filter_upwards [(direct_iid p).quasiMeasurePreserving.ae h] with x hx
  intro n
  have e : letters p hq x n = readLoop p hq (direct x n) := by
    simp only [letters,stream,symbol,shift_iter,zero_add,direct]
  exact (join_read p hq hx n).trans e.symm

theorem right_read (hq : Continuous q) :
    ∀ᵐ x ∂spaceLaw p, ∀ n, readings p (show Continuous q⁻¹ from hq.inv) (rightPath q) x n =
      reverseLoop (opposite p hq x n) := by
  have hi : Continuous q⁻¹ := hq.inv
  have h : ∀ᵐ u ∂iid (iid p), ∀ i, 0 < firstReturn q⁻¹ (u i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi
      (fun _ : ℕ => iid p) i).quasiMeasurePreserving.ae (returns_ae hi p)
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [(inverse_iid p hq).quasiMeasurePreserving.ae h,
    (measurePreserving_eval_infinitePi
      (fun _ : ℤ => iid p) (-(n:ℤ))).quasiMeasurePreserving.ae (turn_read p hq)] with x hx he
  have e : opposite p hq x n = readLoop p hq (x (-(n:ℤ))) := by
    simp only [opposite,stream,symbol,inverse_iter,zero_sub]
  rw [e]
  exact (join_read p hi hx n).trans he

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
