import IndependentCoding
import HitProbability

/-! For the same Bernoulli law as in the critical example, compute
arbitrary measurable events below a prefix by an exact binary split. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ENNReal NNReal
namespace Critical.Cantor.Fibre

open Tree Quad Walk FlagRecovery.Barrier.Address

variable {K : Set Point} {p : ℝ}

theorem part_prepend (i : Bool) (x : Stream) (n : ℕ) :
    part (prepend i x) (n+1) = i :: part x n := by
  induction n with
  | zero => simp [part,prepend]
  | succ n ih =>
    rw [part_succ,ih,part_succ x]
    rfl

theorem code_prepend (k : Attractor K) (i : Bool) (x : Stream) :
    code k (prepend i x) = branch i (code k x) := by
  by_contra ne
  have d := dist_pos.mpr ne
  obtain ⟨n,small⟩ := exists_pow_lt_of_lt_one (show 0 <
    dist (code k (prepend i x)) (branch i (code k x)) / 6 by positivity)
    (show (61:ℝ)/100 < 1 by norm_num)
  have a := code_mem k (prepend i x) (n+1)
  rw [part_prepend] at a
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := code_mem k x n
  have diff : dist u v ≤ 6 := by
    linarith [k.bounded u hu,k.bounded v hv,dist_triangle u 0 v,dist_comm (0:Point) v]
  have h := (word_dist (i :: part x n) u v).trans
    (mul_le_mul_of_nonneg_left diff (by positivity))
  rw [eu,show word (i :: part x n) v = branch i (code k x) by rw [← ev]; rfl,
    List.length_cons,part_length,pow_succ] at h
  linarith only [h,small,d]

def event (μ : Measure Point) (S : Set Point) (w : Path) := μ.real (word w ⁻¹' S)

theorem source_full (k : Attractor K) (hp : Range p) :
    ∀ᵐ x ∂source k hp, x ∈ K := by
  rw [source,bernoulli,draw]
  apply (ae_map_iff (p := fun x => x ∈ K) (code_cont k).measurable.aemeasurable
    k.compact.isClosed.measurableSet).mpr
  exact ae_of_all _ fun x => by simpa [part,cyl,word] using code_mem k x 0

theorem event_split (k : Attractor K) (hp : Range p)
    {S : Set Point} (hs : MeasurableSet S) (w : Path) :
    event (source k hp) S w =
      (1-p)*event (source k hp) S (w++[false]) + p*event (source k hp) S (w++[true]) := by
  let coinLaw := coin ⟨p,hp.1.le⟩ (show (⟨p,hp.1.le⟩ : NNReal) ≤ 1 from hp.lt.le)
  have cont (i : Bool) : Measurable (branch i) := (word_cont [i]).measurable
  have e := invariant coinLaw (code k) branch (code_cont k).measurable cont
    (code_prepend k) _ ((word_cont w).measurable hs)
  unfold coinLaw at e
  rw [Fintype.sum_bool,add_comm,coin_left,coin_right] at e
  rw [event,event,event,Quad.append,Quad.append]
  exact e

end Critical.Cantor.Fibre
end
