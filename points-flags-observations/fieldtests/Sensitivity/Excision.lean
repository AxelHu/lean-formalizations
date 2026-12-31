import Sensitivity.Profile

/-! # Deleting a fixed block in a random matrix product -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
open Matrix

section Blocks

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {T : Set A}
    {P : ∀ n, (Fin n → A) → Basis I} {F : (ℕ → A) → Basis I}
def measured (T : Set A) (P : ∀ n, (Fin n → A) → Basis I)
    (n : ℕ) (w : Fin n → A) := (words T n).indicator (fun z => profile (P n z)) w

omit [StandardBorelSpace A] in
theorem measurable_profile [MeasurableSingletonClass A]
    (hT : T.Countable) (P : ∀ n, (Fin n → A) → Basis I) (n : ℕ) :
    Measurable (measured T P n) := by
  intro S _
  by_cases hz : 0 ∈ S
  · apply MeasurableSet.of_compl
    apply ((words_countable hT n).mono ?_).measurableSet
    intro w hw
    by_contra hn
    apply hw
    change (words T n).indicator _ w ∈ S
    rw [indicator_of_notMem hn]
    exact hz
  apply ((words_countable hT n).mono ?_).measurableSet
  intro w hw
  by_contra hn
  change (words T n).indicator _ w ∈ S at hw
  rw [indicator_of_notMem hn] at hw
  exact hz hw

omit [LinearOrder I] [StandardBorelSpace A] in
theorem blocks {Z : ∀ n, (Fin n → A) → I → ℝ} (hz : ∀ n, Measurable (Z n)) (m : ℕ) :
    Controlled (iid p) (fun b i w => ∀ k ≤ m, ∀ j,
      |Z k (takeWord k (tailSeq i w)) j| ≤ b) := by
  have ho : Controlled (iid p) (fun b i w => ∀ k : Fin (m+1), ∀ j,
      |Z k (takeWord k (tailSeq i w)) j| ≤ b) := by
    apply Controlled.all
    intro k
    apply Controlled.all
    intro j
    exact Controlled.stationary ((measurable_pi_apply j).comp
      ((hz k).comp (measurable_takeWord k))) (shift_law p)
  apply ho.lift
  intro b _
  exact ⟨b,fun _ _ h c hc k hk j => (h ⟨k,by omega⟩ j).trans hc⟩

end Blocks

section Ready

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {T : Set A}
    {P : ∀ n, (Fin n → A) → Basis I} {F : (ℕ → A) → Basis I}
def Valid (T : Set A) (P : ∀ n, (Fin n → A) → Basis I) (F : (ℕ → A) → Basis I)
    (b : ℝ) (n : ℕ) (w : ℕ → A) : Prop :=
  Upper (triangle P F n w).val ∧
    ∀ i, |measured T P n (takeWord n w) i - diagLog (triangle P F n w) i| ≤ b

theorem clean (h : Adapted p P F) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) :
    Controlled (iid p) (Valid T P F) := by
  have hz : Controlled (iid p) (fun _ n w => takeWord n w ∈ words T n) :=
    Controlled.of_ae (words_ae ht)
  apply (((compare_profile h hT ht).both hz).both (Controlled.of_ae h.triangular)).lift
  intro b _
  refine ⟨b,?_⟩
  rintro n w ⟨⟨he,hw⟩,hu⟩ c hc
  refine ⟨hu,?_⟩
  rw [measured,indicator_of_mem hw]
  exact fun i => (he i).trans hc

omit [StandardBorelSpace A] in
theorem shifted {f : ℝ → ℕ → (ℕ → A) → Prop} (h : Controlled (iid p) f)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ n i : ℕ, ∃ U : Set (ℕ → A), MeasurableSet U ∧
      (iid p).real Uᶜ ≤ σ ∧ ∀ w ∈ U, f b n (tailSeq i w) := by
  obtain ⟨b,hb,h'⟩ := h σ hσ
  refine ⟨b,hb,?_⟩
  intro n i
  obtain ⟨U,hU,hu,hx⟩ := h' n
  refine ⟨tailSeq i ⁻¹' U,(measurable_tailSeq _) hU,?_,
    fun w hw => hx _ hw _ le_rfl⟩
  rw [← preimage_compl,(shift_law p i).measureReal_preimage hU.compl.nullMeasurableSet]
  exact hu

end Ready

section Excise

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {T : Set A}
    {P : ∀ n, (Fin n → A) → Basis I} {F : (ℕ → A) → Basis I}
variable {G : Type*} [Group G] {g : G → Basis I} {L : A → G}
omit [MeasurableSpace A] [StandardBorelSpace A] in
/-- Compare the word to its two surviving pieces. Neither the
conditioning word nor its middle block is assumed typical a priori. -/
theorem excise (hg : Lifts g) {i k r : ℕ} {b c : ℝ} {w : ℕ → A}
    (u : Valid T (Walk g L) F b (i+k+r) w)
    (v : Valid T (Walk g L) F b i w)
    (z : Valid T (Walk g L) F b k (tailSeq i w))
    (a : Valid T (Walk g L) F b r (tailSeq (i+k) w))
    (f : ∀ j, |measured T (Walk g L) k (takeWord k (tailSeq i w)) j| ≤ c) (j : I) :
    |measured T (Walk g L) (i+k+r) (takeWord (i+k+r) w) j -
      (measured T (Walk g L) i (takeWord i w) j +
        measured T (Walk g L) r (takeWord r (tailSeq (i+k) w)) j)| ≤ 4*b+c := by
  have h := log_add hg v.1 z.1 j
  have hu : Upper (triangle (Walk g L) F (i+k) w).val := by
    have he : tailSeq (i+k) w = tailSeq k (tailSeq i w) := by
      funext s; simp only [tailSeq]; congr 1; omega
    unfold triangle Walk
    simp only [Function.comp_apply,join_position,he]
    exact lift_product hg _ _ _ _ _ v.1 z.1
  have h' := log_add hg hu a.1 j
  have h₀ := abs_le.mp (u.2 j)
  have h₁ := abs_le.mp (v.2 j)
  have h₂ := abs_le.mp (z.2 j)
  have h₃ := abs_le.mp (a.2 j)
  have h₄ := abs_le.mp (f j)
  rw [abs_le]
  constructor <;> linarith only [h,h',h₀,h₁,h₂,h₃,h₄]

end Excise

section Stable

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {T : Set A}
    {P : ∀ n, (Fin n → A) → Basis I} {F : (ℕ → A) → Basis I}
variable {G : Type*} [Group G] {g : G → Basis I} {L : A → G}
/-- Tight perturbations for every bounded block, with no norm or
entropy restriction on the letter distribution. -/
theorem stable (hg : Lifts g) (h : Adapted p (Walk g L) F)
    (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) :
    Stable p (measured T (Walk g L)) := by
  intro m σ hσ
  have hσ' : 0 < σ/5 := by positivity
  obtain ⟨b,hb,h'⟩ := shifted (clean h hT ht) hσ'
  obtain ⟨c,hc,h''⟩ := blocks (p := p) (measurable_profile hT (Walk g L)) m _ hσ'
  refine ⟨4*b+c,by linarith,?_⟩
  intro n i k hi hk
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨U,hU,hu,gu⟩ := h' (i+k+r) 0
  obtain ⟨V,hV,hv,gv⟩ := h' i 0
  obtain ⟨Z,hZ,hz,gz⟩ := h' k i
  obtain ⟨A₁,hA,ha,ga⟩ := h' r (i+k)
  obtain ⟨B,hB,hf,gf⟩ := h'' i
  refine ⟨U ∩ (V ∩ (Z ∩ (A₁ ∩ B))),hU.inter (hV.inter (hZ.inter (hA.inter hB))),?_,?_⟩
  · simp only [compl_inter]
    have h₁ := measureReal_union_le (μ := iid p) A₁ᶜ Bᶜ
    have h₂ := measureReal_union_le (μ := iid p) Zᶜ (A₁ᶜ ∪ Bᶜ)
    have h₃ := measureReal_union_le (μ := iid p) Vᶜ (Zᶜ ∪ (A₁ᶜ ∪ Bᶜ))
    have h₄ := measureReal_union_le (μ := iid p) Uᶜ (Vᶜ ∪ (Zᶜ ∪ (A₁ᶜ ∪ Bᶜ)))
    linarith only [h₁,h₂,h₃,h₄,hu,hv,hz,ha,hf]
  intro u v
  let z := measured T (Walk g L)
  refine ⟨fun j => z i u j + z r (takeWord r v) j,?_⟩
  rintro w ⟨wu,wv,wz,wa,wb⟩ rfl rfl j
  exact excise hg (gu w wu) (gv w wv) (gz w wz) (ga w wa)
    (gf w wb c le_rfl k hk) j

end Stable

end LocalTest.Masked.Sensitivity
end
