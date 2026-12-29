import SharpTransit

/-!
## The sharp simultaneous test on the original iid space

Only the construction of the clock and diagonal processes is upstream
from this file. The limiting assertion is pushed back from the auxiliary
space to the *original* path law, including the zero-radius case.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

theorem ln_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem Lower.binary {f : ℕ → ℝ} {a : ℝ} (h : Lower (normalized f) a) :
    Lower (normalized (fun n => f n / Real.log 2)) (a / Real.log 2) where
  above b hb := by
    filter_upwards [h.above _ ((lt_div_iff₀ ln_two).mp hb)] with n hn
    rw [normalized,div_right_comm]
    exact (le_div_iff₀ ln_two).mpr hn
  near b hb := (h.near _ ((div_lt_iff₀ ln_two).mp hb)).mono fun n hn => by
    rw [normalized,div_right_comm]
    exact (div_le_iff₀ ln_two).mpr hn

variable {I D Ω G J K E : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype J] [Fintype K] [Nonempty K] [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {T : ∀ j, I → V j →L[ℝ] V j} {A : ∀ j, D → V j →L[ℝ] V j} {a : K → J → ℝ}
  {B : J → Set (ℝ × E)} {L : J → ℝ} {S : Ω → ℕ → E}
  {w : Ω → ℕ → I} {r : Ω → ℕ → D} {t : Ω → ℕ → ℕ} {M : Ω → ℕ → ℝ}
  {c : ℝ} {q : I → G}

/-- First-return data, with the moment recorded once per excursion.
There is no martingale approximation or conclusion about products here. -/
structure Excursion (μ : Measure Ω) (q : I → G) (w : Ω → ℕ → I) (r : Ω → ℕ → D)
    (T : ∀ j, I → V j →L[ℝ] V j) (A : ∀ j, D → V j →L[ℝ] V j)
    (t : Ω → ℕ → ℕ) (M : Ω → ℕ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  start : ∀ᵐ x ∂μ, t x 0 = 0
  increasing : ∀ᵐ x ∂μ, StrictMono (t x)
  complete : ∀ᵐ x ∂μ, CompleteReturns q (w x) (t x)
  speed : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (t x n : ℝ) / n) atTop (𝓝 c)
  letters : ∀ᵐ x ∂μ, ∀ j, Returns (T j ∘ w x) (A j ∘ r x) (t x)
  nonneg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ M x i
  control : ∀ᵐ x ∂μ, ∀ j, Control (T j ∘ w x) (M x)
  law : ∀ n, IdentDistrib (fun x => budget (M x) (t x) n)
    (fun x => budget (M x) (t x) 0) μ μ
  moment : Integrable (fun x => (budget (M x) (t x) 0)^2) μ

theorem Excursion.link (e : Excursion μ q w r T A t M c) (a : K → J → ℝ) :
    ∀ᵐ x ∂μ, ∀ n, jointCost T a (readWord (w x) (t x n)) = sample a A r x n := by
  filter_upwards [e.letters,e.start,e.increasing] with x h h0 hm
  intro n
  rw [← chronological]
  exact link_total h h0 hm.monotone a n

variable [IsProbabilityMeasure μ] [∀ j, Nontrivial (V j)]

omit [Fintype J] in
theorem Excursion.envelope (e : Excursion μ q w r T A t M c) (j : J) :
    ∀ᵐ x ∂μ, Envelope (A j ∘ r x) := by
  filter_upwards [e.letters,e.control,ae_scale_small e.law e.moment] with x h ctrl gap
  exact (h j).envelope (ctrl j) gap

theorem Excursion.lower (e : Excursion μ q w r T A t M c)
    (tie : Critical a B L) (fam : ∀ j, Family μ S r (A j) (B j))
    (walk : ∀ᵐ x ∂μ, Strassen (S x)) :
    ∀ᵐ x ∂μ, Lower (normalized (fun n => jointCost T a (readWord (w x) n)))
      (-radius (vectors a B L) / Real.sqrt c) := by
  apply on_clock tie fam walk e.pos (e.increasing.mono fun _ h => h.tendsto_atTop)
    e.speed _ (e.link a)
  filter_upwards [e.control,e.nonneg,ae_scale_small e.law e.moment] with x h nn gap
  simp_rw [← chronological]
  exact downward h nn tie.positive gap

/-- All martingale coordinates and the radius use ln. The published
normalization has binary logarithms and a clock measured in letters. -/
def coefficient (a : K → J → ℝ) (B : J → Set (ℝ × E)) (L : J → ℝ) (c : ℝ) :=
  radius (vectors a B L) / Real.sqrt c / Real.log 2

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
    {p : Measure I} [IsProbabilityMeasure p]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]

def binaryCost (T : ∀ j, I → V j →L[ℝ] V j) (a : K → J → ℝ) (u : List I) :=
  jointCost T a u / Real.log 2

/-- A statement about the canonical iid law, in the units of the paper. -/
structure Simultaneous (p : Measure I) (T : ∀ j, I → V j →L[ℝ] V j) (a : K → J → ℝ)
    (κ : ℝ) : Prop where
  nonneg : 0 ≤ κ
  exact_value : ∀ᵐ u ∂iid p, liminf
    (fun n => ((binaryCost T a (readWord u n) / iteratedScale n : ℝ) : EReal)) atTop =
    ((-κ : ℝ) : EReal)
  positive : 0 < κ ↔ Strict p (binaryCost T a)
  vanishing : κ = 0 → ∀ u : List I, (∀ i ∈ u, i ∈ p.support) → 0 ≤ binaryCost T a u

theorem simultaneous (law : MeasurePreserving w μ (iid p)) (hq : Continuous q)
    (hp : ∀ j, Continuous (T j)) (inj : ∀ j i, Function.Injective (T j i))
    (e : Excursion μ q w r T A t M c)
    (tie : Critical a B L) (fam : ∀ j, Family μ S r (A j) (B j))
    (walk : ∀ᵐ x ∂μ, Strassen (S x)) :
    Simultaneous p T a (coefficient a B L c) := by
  have lo := e.lower tie fam walk
  have pc := Real.sqrt_pos.mpr e.pos
  have strict : 0 < coefficient a B L c ↔ Strict p (binaryCost T a) := by
    rw [coefficient,lt_div_iff₀ ln_two,zero_mul,lt_div_iff₀ pc,zero_mul]
    constructor
    · intro pos
      obtain ⟨u,ne,supp,neg⟩ := strict_of_lower law (joint_zero T a)
        (div_neg_of_neg_of_pos (neg_neg_of_pos pos) pc) lo
      exact ⟨u,ne,supp,div_neg_of_neg_of_pos neg ln_two⟩
    · rintro ⟨u,ne,supp,neg⟩
      apply positive_of_strict law hq hp inj tie fam e.complete (e.link a)
      exact ⟨u,ne,supp,by simpa using (div_lt_iff₀ ln_two).mp neg⟩
  refine ⟨div_nonneg (div_nonneg (radius_nonneg _) pc.le) ln_two.le, ?_,strict,?_⟩
  · rw [← law.map_eq]
    apply (ae_map_iff law.measurable.aemeasurable ?_).mpr
    · filter_upwards [lo] with x hx
      rw [coefficient,← neg_div,← neg_div]
      exact hx.binary.liminf
    · apply measurableSet_eq_fun _ measurable_const
      apply Measurable.liminf
      intro n
      exact (((continuous_cost hp inj a n).measurable.div_const _).div_const _).coe_real_ereal
  · intro zero u supp
    by_contra! neg
    have ne : u ≠ [] := by
      rintro rfl
      simp [binaryCost,joint_zero] at neg
    exact (strict.mpr ⟨u,ne,supp,neg⟩).ne' zero

end FlagRecovery.Barrier.Passage.Sharp
end
