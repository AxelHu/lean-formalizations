import TailInformation
import PosteriorUpdates
import BoundaryCriteria

/-! ### TailEntropy -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

/-- Conditional entropy, also defined for arbitrary standard Borel laws.
An atomless component of positive conditional mass is allowed. -/
def entropy (μ : Measure Ω) [IsFiniteMeasure μ] (c : Ω → B) (g : Ω → Z) :=
  excess μ c g g

omit [Nonempty B] in
theorem swap_cost (hc : Measurable c) (ha : Measurable a) (hv : Measurable v) :
    excess μ c a v = excess μ c v a :=
  (relative_excess hc ha hv).symm

theorem entropy_refine (hc : Measurable c) (ha : Measurable a) (hv : Measurable v) :
    entropy μ c v = excess μ c a v + entropy μ (fun w ↦ (c w,a w)) v := by
  rw [swap_cost hc ha hv]
  unfold entropy
  rw [← chain_cost hc hv ha hv]
  apply le_antisymm
  · exact post_cost hc hv (ha.prodMk hv) hv measurable_snd.snd
      (ae_of_all _ fun _ ↦ rfl)
  have h := post_cost (μ := μ) hc hv (hv.prodMk ha) (ha.prodMk hv)
    (measurable_snd.snd.prodMk measurable_snd.fst) (ae_of_all _ fun _ ↦ rfl)
  have hz : excess μ (fun w ↦ (c w,v w)) a v = 0 :=
    klDiv_eq_zero_iff.mpr (sufficient_of_reading (hc.prodMk hv) ha hv measurable_snd
      (ae_of_all _ fun _ ↦ rfl))
  rw [chain_cost hc hv hv ha,swap_cost (hc.prodMk hv) hv ha,hz,add_zero] at h
  exact h

end FlagRecovery.PositionTail
end

/-! ### EntropyChange -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

theorem output_cost (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    {f : B × A → Y} (hf : Measurable f) (he : ∀ᵐ w ∂μ, f (c w,a w) = v w) :
    entropy μ c v ≤ entropy μ c a := by
  unfold entropy
  apply (post_cost hc hv ha hv hf he).trans
  rw [swap_cost hc hv ha]
  exact post_cost hc ha ha hv hf he

theorem entropy_map (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    {f : B × A → Y} (hf : Measurable f) (he : ∀ᵐ w ∂μ, f (c w,a w) = v w)
    {d : B × Y → A} (hd : Measurable d) (hr : ∀ᵐ w ∂μ, d (c w,v w) = a w) :
    entropy μ c v = entropy μ c a :=
  le_antisymm (output_cost hc ha hv hf he) (output_cost hc hv ha hd hr)

omit [StandardBorelSpace B] [Nonempty B] in
lemma predictive_entropy (hc : Measurable c) (hv : Measurable v)
    (K : Kernel B Y) [IsMarkovKernel K]
    (he : (μ.map fun w ↦ (c w,v w)) = μ.map c ⊗ₘ K) :
    let ρ := μ.map fun w ↦ (c w,v w)
    entropy μ c v = klDiv (ρ ⊗ₘ Kernel.deterministic Prod.snd measurable_snd)
      (ρ ⊗ₘ K.comap Prod.fst measurable_fst) := by
  have hb : posterior μ c v =ᵐ[μ.map c] K := by
    unfold posterior
    simp only [he]
    exact condKernel_compProd _ _
  have hm : (μ.map fun w ↦ (c w,v w)).map Prod.fst = μ.map c :=
    Measure.fst_map_prodMk hv
  rw [← hm] at hb
  have hk : ((μ.map fun w ↦ (c w,v w)) ⊗ₘ (posterior μ c v).comap Prod.fst measurable_fst) =
      (μ.map fun w ↦ (c w,v w)) ⊗ₘ K.comap Prod.fst measurable_fst :=
    Measure.compProd_congr (ae_of_ae_map measurable_fst.aemeasurable hb)
  dsimp only
  rw [entropy,excess,hk,Measure.compProd_deterministic,
    Measure.map_map (by fun_prop) (hc.prodMk hv)]
  rfl

end FlagRecovery.PositionTail
end

/-! ### EntropyFuture -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

/-- With the preceding record and the revealed letter the entire
future entropy is untouched. There is no subtraction of extended reals. -/
theorem entropy_next {T : Ω → Ω} (D : Record μ c T a) (hv : Measurable v) :
    entropy μ (fun w ↦ (c w,a w)) (v ∘ T) = entropy μ c v := by
  let j := fun w ↦ (c w,a w)
  let l := fun w ↦ (j w,v (T w))
  let f := fun x : (B × A) × Y ↦ (D.pull x.1,x.2)
  have hf : Measurable f := (D.map_pull.comp measurable_fst).prodMk measurable_snd
  have hj : Measurable j := D.observable.prodMk D.letter
  have hl : Measurable l := hj.prodMk (hv.comp D.shift)
  have he : (μ.map l).map f = μ.map fun w ↦ (c w,v w) := by
    rw [Measure.map_map hf hl]
    have hx : (μ.map (f ∘ l)) = μ.map ((fun w ↦ (c w,v w)) ∘ T) :=
      Measure.map_congr (D.backward.mono fun _ h ↦ Prod.ext h.symm rfl)
    rw [hx, ← Measure.map_map (D.observable.prodMk hv) D.shift,D.stationary]
  have h := pull_cost (μ.map l) hf
    (Kernel.deterministic Prod.snd measurable_snd)
    ((posterior μ c v).comap Prod.fst measurable_fst)
  rw [he] at h
  rw [predictive_entropy hj (hv.comp D.shift) _ (D.next_law hv),
    predictive_entropy D.observable hv _ (joint_posterior hv)]
  exact h

end FlagRecovery.PositionTail
end

/-! ### EntropyWalk -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {g : (ℕ → A) → Z}

open PairCost

variable {M G : Type*} [MeasurableSpace M] [MeasurableSpace G]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [Monoid G] [StandardBorelSpace G] [MeasurableMul₂ G]
    {L : A → G} {m : A → M}

def productAt (L : A → G) (n : ℕ) (w : ℕ → A) :=
  position L (takeWord n w)

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace G] in
@[fun_prop] lemma measurable_productAt (hL : Measurable L) (n : ℕ) :
    Measurable (productAt L n) :=
  (measurable_position hL n).comp (measurable_takeWord n)

def walk_entropy (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (n : ℕ) := entropy (iid p) (marks m) (productAt L n)

def per_step (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (n : ℕ) := excess (iid p) (marks m) first (productAt L n)

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M] in
def mark_record (p : Measure A) [IsProbabilityMeasure p] (hm : Measurable m) :
    Record (iid p) (marks m) (tailSeq 1) first where
  observable := measurable_marks hm
  shift := measurable_tailSeq 1
  letter := measurable_first
  fresh := by
    refine ⟨Kernel.const _ p,inferInstance,measurable_marks hm,?_⟩
    have h : (Kernel.const (ℕ → M) p).comap (marks m) (measurable_marks hm) =
        Kernel.const _ p := by
      ext w s
      rfl
    rw [h,Measure.compProd_const]
    exact PairCost.peel p
  push := fun u ↦ prepend (m u.2) u.1
  map_push := measurable_prepend.comp ((hm.comp measurable_snd).prodMk measurable_fst)
  forward := by
    refine ae_of_all _ fun w ↦ ?_
    funext j
    cases j <;> rfl
  pull := fun u ↦ tailSeq 1 u.1
  map_pull := (measurable_tailSeq 1).comp measurable_fst
  backward := ae_of_all _ fun _ ↦ rfl

/-- Entropy increments for a measurable monoid with left cancellation.
All three terms can be infinite. -/
theorem walk_recursion [IsLeftCancelMul G] (hL : Measurable L) (hm : Measurable m)
    (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    walk_entropy p L m (n+1) = per_step p L m (n+1) + walk_entropy p L m n := by
  let y := fun w ↦ (marks m w,first w)
  let q := fun z : A × G ↦ (z.1,L z.1 * z.2)
  have he : MeasurableEmbedding q := by
    apply Measurable.measurableEmbedding (by unfold q; fun_prop)
    rintro ⟨a,b⟩ ⟨d,e⟩ h
    have ha : a = d := congrArg Prod.fst h
    subst d
    have hb : L a * b = L a * e := congrArg Prod.snd h
    rw [mul_left_cancel hb]
  obtain ⟨B,hB,hb⟩ := he.exists_measurable_extend measurable_snd (fun _ ↦ inferInstance)
  have hy : Measurable y := (measurable_marks hm).prodMk measurable_first
  have hx (w : ℕ → A) : L (first w) * productAt L n (tailSeq 1 w) =
      productAt L (n+1) w := (position_step L (takeWord (n+1) w)).symm
  rw [walk_entropy,entropy_refine (measurable_marks hm) measurable_first (measurable_productAt hL _)]
  apply congrArg (_ + ·)
  apply Eq.trans _ (entropy_next (mark_record p hm) (measurable_productAt hL n))
  apply entropy_map hy ((measurable_productAt hL n).comp (measurable_tailSeq 1))
    (measurable_productAt hL (n+1)) (f := fun u ↦ L u.1.2 * u.2)
    (by fun_prop) (ae_of_all _ hx) (d := fun u ↦ B (u.1.2,u.2)) (by fun_prop)
  apply ae_of_all
  intro w
  rw [← hx]
  exact congrFun hb (first w,productAt L n (tailSeq 1 w))

end FlagRecovery.PositionTail
end
