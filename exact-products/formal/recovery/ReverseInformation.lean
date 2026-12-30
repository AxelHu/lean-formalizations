import ConditionalGains
import RelativeChannels
import InfiniteObservations
import PrefixTransport

/-! ### SingularRestart -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

variable {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] {w : Ω → B}

/-- With yesterday's letter and record known, today's observation
and test have exactly their original conditional information. -/
theorem restart_information (D : Record μ v T a) (hg : Measurable g) (hw : Measurable w) :
    excess μ (fun x ↦ (v x,a x)) (w ∘ T) (g ∘ T) = excess μ v w g := by
  let f := fun t : (Y × A) × Z ↦ (D.pull t.1,t.2)
  have hf : Measurable f := (D.map_pull.comp measurable_fst).prodMk measurable_snd
  have hd := D.observable.prodMk D.letter
  have he : ∀ᵐ x ∂μ, f ((v x,a x), g (T x)) = (v (T x),g (T x)) :=
    D.backward.mono fun _ h ↦ Prod.ext h.symm rfl
  apply le_antisymm
  · let F := fun t : (Y × Z) × A ↦ ((D.push (t.1.1,t.2),t.2),t.1.2)
    have hm : Measurable F := by have := D.map_push; unfold F; fun_prop
    refine shift_loses (b := id) D D.observable measurable_id hg hd (hg.comp D.shift) hw
      D.map_pull hm ?_ (D.backward.mono fun _ h ↦ h.symm)
    exact D.forward.mono fun _ h ↦ Prod.ext (Prod.ext h.symm rfl) rfl
  · rw [swap_cost hd (hw.comp D.shift) (hg.comp D.shift)]
    rw [Stopped.predict (hg.comp D.shift) (hw.comp D.shift)
      ((posterior μ v w).comap D.pull D.map_pull) (D.next_law hw)]
    rw [← relative_excess D.observable hw hg]
    refine le_trans ?_ (drop_given (hd.prodMk (hg.comp D.shift)) (hw.comp D.shift) hf he
      ((posterior μ v w).comap Prod.fst measurable_fst))
    apply le_of_eq
    let U := fun x ↦ (v x,g x)
    have hU : Measurable U := D.observable.prodMk hg
    have h1 : μ.map U = μ.map (U ∘ T) := by
      rw [← Measure.map_map hU D.shift,D.stationary]
    have h2 : (μ.map fun x ↦ (U x,w x)) = μ.map (fun x ↦ (U (T x),w (T x))) := by
      exact (Measure.map_map (hU.prodMk hw) D.shift (μ := μ) |>.symm.trans
        (congrArg (fun u ↦ u.map (fun x ↦ (U x,w x))) D.stationary)).symm
    unfold relative given
    exact congrArg₂ klDiv h2 (congrArg (fun u ↦
      u ⊗ₘ (posterior μ v w).comap Prod.fst measurable_fst) h1)

end FlagRecovery.Increments

/-! ### SingularSplit -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

open FlagRecovery.Polygon

variable {L : Motion Y A Z}

/-- The part of a future test lost through a forward update is exactly
its information about the future target on the inverse fibre. -/
theorem inverse_step (R : Realizes L μ v a g T)
    {B : Type*} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    {w : Ω → B} (hw : Measurable w) :
    excess μ v w g =
      excess μ (fun x ↦ (v x,a x)) (w ∘ T) g +
      excess μ (fun x ↦ ((v x,a x),g x)) (w ∘ T) (g ∘ T) := by
  let D := visible_record R
  let f := fun t : (Y × A) × Z ↦ (L.move ((D.pull t.1,t.1.2),t.2),t.2)
  have hf : Measurable f := by
    have := D.map_pull
    unfold f
    fun_prop
  have he : ∀ᵐ x ∂μ, f ((v x,a x),g (T x)) = (g x,g (T x)) := by
    filter_upwards [D.backward,R.carry] with x h1 h2
    unfold f
    simp only [← h1,h2]
  have hd := R.visible.prodMk R.letter
  have hy := R.target.comp R.shift
  have ha := hw.comp R.shift
  rw [← chain_cost hd ha R.target hy, ← restart_information D R.target hw]
  apply le_antisymm
  · exact post_cost hd ha (R.target.prodMk hy) hy measurable_snd.snd
      (ae_of_all _ fun _ ↦ rfl)
  · exact post_cost hd ha hy (R.target.prodMk hy) hf he

omit [Nonempty A] [MeasurableSpace Ω] in
lemma split_prefix (n m : ℕ) :
    ∃ f : (Fin (n+m) → A) → (Fin n → A) × (Fin m → A),
      MeasurableEmbedding f ∧ ∀ x : Ω, f (takeWord (n+m) (tape T a x)) =
        (takeWord n (tape T a x),takeWord m (tape T a (T^[n] x))) := by
  let f := fun w : Fin (n+m) → A ↦
    (fun i : Fin n ↦ w (Fin.castAdd m i),fun i : Fin m ↦ w (Fin.natAdd n i))
  refine ⟨f, Measurable.measurableEmbedding (by unfold f; fun_prop) ?_, ?_⟩
  · intro u w h
    funext i
    by_cases hi : i.val < n
    · exact congrFun (congrArg Prod.fst h) ⟨i.val,hi⟩
    · have ht := congrFun (congrArg Prod.snd h) ⟨i.val-n,by omega⟩
      have e : Fin.natAdd n (⟨i.val-n,by omega⟩ : Fin m) = i := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      exact (congrArg u e.symm).trans (ht.trans (congrArg w e))
  · intro x
    apply Prod.ext
    · rfl
    · funext i
      change a (T^[n+i.val] x) = a (T^[i.val] (T^[n] x))
      rw [Nat.add_comm,Function.iterate_add_apply]

end FlagRecovery.Increments

/-! ### SingularOverlap -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

open FlagRecovery.Polygon

variable {L : Motion Y A Z}

/-- The two adjacent blocks may be read either separately or together,
with no subtraction and even when the information is infinite. -/
theorem overlap (R : Realizes L μ v a g T) (n m : ℕ) :
    amount μ v a T g n + amount μ v a T g m =
    amount μ v a T g (n+m) +
      excess μ (fun x ↦ ((v x,takeWord n (tape T a x)),g x))
        ((takeWord m ∘ tape T a) ∘ T^[n]) (g ∘ T^[n]) := by
  let w := fun j ↦ takeWord j ∘ tape T a
  have hw (j : ℕ) : Measurable (w j) :=
    (measurable_takeWord j).comp (measurable_tape R.shift R.letter)
  obtain ⟨K,D,_⟩ := prefix_motion R n
  have hm := (hw m).comp (R.shift.iterate n)
  obtain ⟨f,hf,h⟩ := split_prefix (T := T) (a := a) n m
  have u : f ∘ w (n+m) = fun x ↦ (w n x,(w m ∘ T^[n]) x) := funext h
  have pair : amount μ v a T g (n+m) = amount μ v a T g n +
      excess μ (fun x ↦ (v x,w n x)) (w m ∘ T^[n]) g := by
    change excess μ v (w (n+m)) g = excess μ v (w n) g + _
    rw [← relative_excess R.visible (hw (n+m)) R.target,
      ← relative_embedding (R.visible.prodMk R.target) (hw (n+m)) measurable_fst hf,
      u, relative_excess R.visible ((hw n).prodMk hm) R.target,
      swap_cost R.visible ((hw n).prodMk hm) R.target,
      chain_cost R.visible R.target (hw n) hm,
      swap_cost R.visible R.target (hw n),
      swap_cost (R.visible.prodMk (hw n)) R.target hm]
  rw [pair, add_assoc]
  exact congrArg (fun z ↦ amount μ v a T g n + z) (inverse_step D (hw m))

/-- The information left on an inverse fibre is the supremum of the
overlap of two finite words. The auxiliary record may be correlated
with the letters and the update need only go forward. -/
theorem inverse_sup (R : Realizes L μ v a g T)
    {G : Y × (ℕ → A) → Z} (hG : Measurable G)
    (h : ∀ᵐ x ∂μ, G (v x,tape T a x) = g x) (n : ℕ) :
    entropy μ (fun x ↦ ((v x,takeWord n (tape T a x)),g x)) (g ∘ T^[n]) =
      ⨆ m, excess μ (fun x ↦ ((v x,takeWord n (tape T a x)),g x))
        ((takeWord m ∘ tape T a) ∘ T^[n]) (g ∘ T^[n]) := by
  obtain ⟨K,D,_⟩ := prefix_motion R n
  let E := visible_record D
  have mt := measurable_tape R.shift R.letter
  have mp := R.visible.prodMk ((measurable_takeWord n).comp mt)
  let f := fun t : ((Y × (Fin n → A)) × Z) × (ℕ → A) ↦ G (E.pull t.1.1,t.2)
  have mf : Measurable f :=
    hG.comp ((E.map_pull.comp measurable_fst.fst).prodMk measurable_snd)
  refine entropy_words (mp.prodMk R.target) (mt.comp D.shift) (R.target.comp D.shift) mf ?_
  filter_upwards [E.backward, at_shift D h] with x hx ht
  exact (congrArg (fun y ↦ G (y,tape T a (T^[n] x))) hx.symm).trans ht

end FlagRecovery.Increments

/-! ### SingularLimit -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

/-- An abstract finite-block identity allows passage to the limit
without subtracting extended real entropies. -/
lemma inverse_limit (d F : ℕ → ℝ≥0∞) (n : ℕ)
    (hd : Antitone d) (hf : d 0 ≠ ∞)
    (h : ∀ m, (∑ j ∈ Finset.range n, d j) + ∑ j ∈ Finset.range m, d j =
      (∑ j ∈ Finset.range (n+m), d j) + F m) :
    ∑ j ∈ Finset.range n, d j = n • (⨅ j, d j) + ⨆ m, F m := by
  have k (m : ℕ) : ∑ j ∈ Finset.range n, d j =
      (∑ j ∈ Finset.range n, d (m+j)) + F m := by
    have fin : ∑ j ∈ Finset.range m, d j ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun j _ ↦ ne_top_of_le_ne_top hf (hd (Nat.zero_le j))
    have e := h m
    rw [Nat.add_comm n m,Finset.sum_range_add, add_assoc, add_comm] at e
    exact (ENNReal.add_right_inj fin).mp e
  apply le_antisymm
  · have lim (j : ℕ) : Tendsto (fun m ↦ d (m+j)) atTop (𝓝 (⨅ i, d i)) :=
      (tendsto_atTop_iInf hd).comp (tendsto_add_atTop_nat j)
    have total : Tendsto (fun m ↦ ∑ j ∈ Finset.range n, d (m+j)) atTop
        (𝓝 (n • (⨅ j, d j))) := by
      simpa using (tendsto_finset_sum (Finset.range n) (fun j _ ↦ lim j))
    apply ge_of_tendsto (total.add_const (⨆ m, F m))
    filter_upwards with m
    exact (k m).trans_le (add_le_add le_rfl (le_iSup F m))
  · rw [ENNReal.add_iSup]
    refine iSup_le fun m ↦ ?_
    have low := Finset.sum_le_sum (s := Finset.range n) fun j _ ↦
      (show (⨅ i, d i) ≤ d (m+j) from iInf_le d _)
    rw [Finset.sum_const,Finset.card_range] at low
    exact (add_le_add low le_rfl).trans_eq (k m).symm

end FlagRecovery.Increments

/-! ### SingularBalance -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

open FlagRecovery.Polygon

variable {L : Motion Y A Z}

/-- Exact information at a fixed depth. A finite first gain suffices.
No rank, group, independence or moment condition is imposed. -/
theorem inverse_balance (R : Realizes L μ v a g T)
    {G : Y × (ℕ → A) → Z} (hG : Measurable G)
    (h : ∀ᵐ x ∂μ, G (v x,tape T a x) = g x)
    (hf : excess μ v a g ≠ ∞) (n : ℕ) :
    amount μ v a T g n = n • (⨅ m, gain μ v a T g m) +
      entropy μ (fun x ↦ ((v x,takeWord n (tape T a x)),g x)) (g ∘ T^[n]) := by
  let D := visible_record R
  have hd := decreasing D R.target L.move_meas R.carry
  have h₀ : gain μ v a T g 0 ≠ ∞ := by rwa [gain_zero D R.target]
  rw [inverse_sup R hG h, gains D R.target]
  apply inverse_limit _ _ n hd h₀
  intro m
  rw [← gains D R.target n, ← gains D R.target m, ← gains D R.target (n+m)]
  exact overlap R n m

/-- A one-letter version separates the asymptotic gain from the loss
of the immediately preceding inverse step. -/
theorem inverse_one (R : Realizes L μ v a g T)
    {G : Y × (ℕ → A) → Z} (hG : Measurable G)
    (h : ∀ᵐ x ∂μ, G (v x,tape T a x) = g x)
    (hf : excess μ v a g ≠ ∞) :
    excess μ v a g = (⨅ m, gain μ v a T g m) +
      entropy μ (fun x ↦ ((v x,a x),g x)) (g ∘ T) := by
  let D := visible_record R
  have b := inverse_balance R hG h hf 1
  rw [gains D R.target,Finset.sum_range_one,gain_zero D R.target,one_smul] at b
  refine b.trans (congrArg (fun z ↦ (⨅ m, gain μ v a T g m) + z) ?_)
  let u := fun x ↦ ((v x,takeWord 1 (tape T a x)),g x)
  let d := fun x ↦ ((v x,a x),g x)
  let P := fun t : (Y × (Fin 1 → A)) × Z ↦ ((t.1.1,t.1.2 0),t.2)
  let Q := fun t : (Y × A) × Z ↦ ((t.1.1,fun _ : Fin 1 ↦ t.1.2),t.2)
  have hu : Measurable u :=
    (R.visible.prodMk ((measurable_takeWord 1).comp (measurable_tape R.shift R.letter))).prodMk
      R.target
  have hv : Measurable d := (R.visible.prodMk R.letter).prodMk R.target
  have hg := R.target.comp R.shift
  have hP : Measurable P := by unfold P; fun_prop
  have hQ : Measurable Q := by unfold Q; fun_prop
  refine rebase hu hv hg hg hg EventuallyEq.rfl hP hQ (ae_of_all _ fun _ ↦ rfl) ?_
  refine ae_of_all _ fun x ↦ Prod.ext (Prod.ext rfl ?_) rfl
  funext j
  rw [Subsingleton.elim j 0]
  rfl

end FlagRecovery.Increments
