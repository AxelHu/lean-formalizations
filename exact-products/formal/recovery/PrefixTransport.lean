import ProductContraction

/-! ### BlockMotion -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

/-- Concatenate two transitions. The second chronological word is
sampled first and supplies the state for sampling the first word. -/
def concatenate (L : Motion Y A Z) (R : Motion Y B Z)
    (e : E ≃ᵐ A × B) : Motion Y E Z where
  law := (R.law ⊗ₖ L.law.comap R.push R.push_meas).map (e.symm ∘ Prod.swap)
  markov := Kernel.IsMarkovKernel.map _ (e.symm.measurable.comp measurable_swap)
  push := fun u ↦ L.push (R.push (u.1,(e u.2).2),(e u.2).1)
  push_meas := by fun_prop
  move := fun u ↦ L.move ((R.push (u.1.1,(e u.1.2).2),(e u.1.2).1),
    R.move ((u.1.1,(e u.1.2).2),u.2))
  move_meas := by fun_prop

lemma concatenate_integral (L : Motion Y A Z) (R : Motion Y B Z)
    (e : E ≃ᵐ A × B) (y : Y) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f u ∂(concatenate L R e).law y) =
      ∫⁻ b, ∫⁻ a, f (e.symm (a,b)) ∂L.law (R.push (y,b)) ∂R.law y := by
  simp only [concatenate]
  rw [Kernel.lintegral_map _ (e.symm.measurable.comp measurable_swap) _ hf]
  exact Kernel.lintegral_compProd _ (L.law.comap R.push R.push_meas) y
    (hf.comp (e.symm.measurable.comp measurable_swap))

lemma concatenate_step (L : Motion Y A Z) (R : Motion Y B Z)
    (e : E ≃ᵐ A × B) {c : Y × (Z × Z) → ℝ≥0∞} (hc : Measurable c) :
    (concatenate L R e).step c = R.step (L.step c) := by
  let S := concatenate L R e
  funext u
  have hm : Measurable (fun a ↦ c (S.carry (u.1,a) u.2)) := by
    unfold Motion.carry
    fun_prop
  refine (concatenate_integral L R e u.1 hm).trans ?_
  apply lintegral_congr
  intro b
  apply lintegral_congr
  intro a
  simp only [S,Motion.carry,concatenate,MeasurableEquiv.apply_symm_apply]

end FlagRecovery.Polygon
end

/-! ### BlockSource -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

variable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {a : Ω → A} {b : Ω → B} {T S : Ω → Ω} {L : Motion Y A Z} {R : Motion Y B Z}

def visible_record (D : Realizes L μ v a g T) : Record μ v T a :=
  ⟨D.visible,D.shift,D.letter,⟨L.law,L.markov,D.visible,D.fresh⟩,
    L.push,L.push_meas,D.forward,D.backward.choose,D.backward.choose_spec.1,
    D.backward.choose_spec.2⟩

lemma at_shift (D : Realizes L μ v a g T) {p : Ω → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, p (T x) := by
  apply ae_of_ae_map D.shift.aemeasurable
  rwa [(visible_record D).stationary]

lemma one_integral (D : Realizes L μ v a g T)
    {f : Ω × A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (T x,a x) ∂μ) = ∫⁻ x, ∫⁻ u, f (x,u) ∂L.law (v x) ∂μ := by
  rw [← lintegral_map hf (D.shift.prodMk D.letter),D.fresh,Measure.lintegral_compProd hf]
  rfl

lemma concatenate_fresh (D : Realizes L μ v a g T) (U : Realizes R μ v b g S)
    (e : E ≃ᵐ A × B) :
    (μ.map fun x ↦ (S (T x),e.symm (a x,b (T x)))) =
      μ ⊗ₘ (concatenate L R e).law.comap v D.visible := by
  have hv := D.visible
  have hb := U.letter
  have ha := D.letter
  have hs := U.shift
  have ht := D.shift
  apply Measure.ext_of_lintegral
  intro f hf
  let k := fun p : Ω × B ↦ ∫⁻ u, f (p.1,e.symm (u,p.2)) ∂L.law (R.push (v p.1,p.2))
  have hk : Measurable k := by
    let Q := L.law.comap (fun p : Ω × B ↦ R.push (v p.1,p.2)) (by fun_prop)
    exact Measurable.lintegral_kernel_prod_right (κ := Q)
      (f := fun p u ↦ f (p.1,e.symm (u,p.2))) (by unfold Function.uncurry; fun_prop)
  have hx : Measurable (fun p : Ω × A ↦ f (S p.1,e.symm (p.2,b p.1))) := by fun_prop
  rw [lintegral_map hf (by fun_prop), Measure.lintegral_compProd hf]
  refine (one_integral D hx).trans ?_
  trans ∫⁻ x, k (S x,b x) ∂μ
  · apply lintegral_congr_ae
    filter_upwards [U.forward] with x hx'
    rw [hx']
  refine (one_integral U hk).trans ?_
  apply lintegral_congr
  intro x
  exact (concatenate_integral L R e (v x) (hf.comp measurable_prodMk_left)).symm

end FlagRecovery.Polygon
end

/-! ### BlockJoin -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

variable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {a : Ω → A} {b : Ω → B} {T S : Ω → Ω} {L : Motion Y A Z} {R : Motion Y B Z}

theorem join_realizations (D : Realizes L μ v a g T) (U : Realizes R μ v b g S)
    (e : E ≃ᵐ A × B) :
    Realizes (concatenate L R e) μ v (fun x ↦ e.symm (a x,b (T x))) g (S ∘ T) := by
  refine ⟨D.visible, e.symm.measurable.comp (D.letter.prodMk (U.letter.comp D.shift)),
    D.target, U.shift.comp D.shift, concatenate_fresh D U e, ?_, ?_, ?_⟩
  · filter_upwards [D.forward, at_shift D U.forward] with x hx hy
    simp only [Function.comp_apply,concatenate,MeasurableEquiv.apply_symm_apply, ← hy, ← hx]
  · filter_upwards [D.carry, at_shift D U.forward, at_shift D U.carry] with x hx hy hz
    simp only [Function.comp_apply,concatenate,MeasurableEquiv.apply_symm_apply,← hy,hz,hx]
  · obtain ⟨F,hF,hf⟩ := D.backward
    obtain ⟨G,hG,hg⟩ := U.backward
    refine ⟨fun p ↦ G (F (p.1,(e p.2).1),(e p.2).2),by fun_prop,?_⟩
    filter_upwards [hf,at_shift D hg] with x hx hy
    simp only [Function.comp_apply,MeasurableEquiv.apply_symm_apply,← hx,← hy]

def vacant (Y A Z : Type*) [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z] :
    Motion Y (Fin 0 → A) Z where
  law := Kernel.const _ (Measure.dirac Fin.elim0)
  markov := inferInstance
  push := Prod.fst
  push_meas := measurable_fst
  move := Prod.snd
  move_meas := measurable_snd

lemma vacant_step (A : Type*) [MeasurableSpace A] (c : Y × (Z × Z) → ℝ≥0∞) :
    (vacant Y A Z).step c = c := by
  funext u
  simp [Motion.step, Motion.carry, vacant]

lemma empty_motion (D : Realizes L μ v a g T) :
    Realizes (vacant Y A Z) μ v (takeWord 0 ∘ tape T a) g id := by
  refine ⟨D.visible,(measurable_takeWord 0).comp (measurable_tape D.shift D.letter),
    D.target,measurable_id,?_,ae_of_all _ fun _ ↦ rfl,ae_of_all _ fun _ ↦ rfl,
    Prod.fst,measurable_fst,ae_of_all _ fun _ ↦ rfl⟩
  have he : (vacant Y A Z).law.comap v D.visible =
      Kernel.const Ω (Measure.dirac (Fin.elim0 : Fin 0 → A)) := by
    ext x s
    rfl
  rw [he,Measure.compProd_const,Measure.prod_dirac]
  exact Measure.map_congr (ae_of_all _ fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _))

end FlagRecovery.Polygon
end

/-! ### BlockPosterior -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Polygon

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Y A B E Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace Z]

variable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {a : Ω → A} {b : Ω → B} {T S : Ω → Ω} {L : Motion Y A Z} {R : Motion Y B Z}

/-- Replace a single letter by its entire chronological prefix, without
an independence assumption on the transitions. -/
theorem prefix_motion (D : Realizes L μ v a g T) (n : ℕ) :
    ∃ K : Motion Y (Fin n → A) Z,
      Realizes K μ v (takeWord n ∘ tape T a) g (T^[n]) ∧
      ∀ c, Measurable c → K.step c = L.cost c n := by
  induction n with
  | zero => exact ⟨vacant Y A Z,empty_motion D,fun c _ ↦ vacant_step A c⟩
  | succ n ih =>
    obtain ⟨R',U,h⟩ := ih
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ A) 0
    have split : takeWord (n+1) ∘ tape T a =
        fun x ↦ e.symm (a x,(takeWord n ∘ tape T a) (T x)) := by
      funext x
      apply e.eq_symm_apply.mpr
      apply Prod.ext
      · rfl
      · funext i
        change a (T^[(Fin.succAbove (0 : Fin (n+1)) i).val] x) = a (T^[i.val] (T x))
        rw [Fin.succAbove_zero, Fin.val_succ, Function.iterate_succ_apply]
    refine ⟨concatenate L R' e, ?_,fun c hc ↦ ?_⟩
    · rw [split, Function.iterate_succ]
      exact join_realizations D U e
    rw [concatenate_step L R' e hc, h _ (L.measurable_step hc), step_cost]

variable [StandardBorelSpace Z] [Nonempty Z] {c : Y × (Z × Z) → ℝ≥0∞}

theorem prefix_transport (D : Realizes L μ v a g T) (n : ℕ) (hc : Measurable c) :
    dispersion μ (fun x ↦ (v x,takeWord n (tape T a x))) g (liftCost Prod.fst c) =
      dispersion μ v g (L.cost c n) := by
  obtain ⟨_,U,h⟩ := prefix_motion D n
  rw [← h c hc]
  exact U.transport hc

end FlagRecovery.Polygon
end
