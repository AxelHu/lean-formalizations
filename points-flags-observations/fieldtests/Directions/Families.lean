import Directions.Trees

/-! # Directional lists chosen before the draw -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Axis

open Finset

variable {d : ℕ} {A : Type*} {S : Finset A} {f : A → Address d} {T : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R M : ℝ} {v : Fin d → E} {x : A → E}

/-- The displacement parameter s is measured in fine mesh units.
The line may start anywhere, so the actual point need not be sampled
from the measure used in choosing the list. -/
def Narrow (x : A → E) (v : E) (R N r : ℝ) (F : Finset A) : Prop :=
  ∀ y : E, Intervals {s : ℝ | ∃ a ∈ F, ‖x a - (y + s • v)‖ ≤ R} N r

lemma empty_narrow (x : A → E) (v : E) (R r : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    Narrow x v R N r ∅ :=
  fun _ ↦ ⟨∅,by simpa using hN,by simp⟩

/-- Bounded functionals adapted to an ordered set of tangent vectors.
Only their values on the diagonal and above it are prescribed. -/
def Dual (v : Fin d → E) (M : ℝ) : Prop :=
  ∃ F : Fin d → (E →ₗ[ℝ] ℝ),
    (∀ i y, |F i y| ≤ M * ‖y‖) ∧ (∀ i, F i (v i) = 1) ∧
    ∀ i j, j < i → F j (v i) = 0

def budget (d : ℕ) (T M R : ℝ) := (2*(M*R)+5)^d*T

theorem split_directions (hR : 0 ≤ R) (hM : 0 ≤ M) (hT : 0 ≤ T) (hu : Dual v M)
    (hs : (S.card : ℝ) < T^d) (x : A → E) :
    ∃ l : Fin d → Finset A,
      (∀ i, l i ⊆ S ∧ Narrow x (v i) R (budget d T M R) (M*R+1) (l i)) ∧
      ∀ a ∈ S, ∃ i, a ∈ l i := by
  obtain ⟨F,hf,hd,ho⟩ := hu
  let u := fun a i ↦ F i (x a)
  let f := index 1 ∘ u
  refine ⟨assigned S f T,?_,covers hT hs⟩
  intro i
  refine ⟨filter_subset _ _,fun y ↦ ?_⟩
  apply line_cover (S := S) (i := i) (u := u) (z := fun j ↦ F j y)
    (mul_nonneg hM hR) hT
  rintro s ⟨a,ha,hs'⟩
  refine ⟨a,ha,?_,?_⟩
  · intro j hj
    have ht := (hf j _).trans (mul_le_mul_of_nonneg_left hs' hM)
    simpa only [u,map_sub,map_add,map_smul,ho i j hj,smul_zero,add_zero] using ht
  have ht := (hf i _).trans (mul_le_mul_of_nonneg_left hs' hM)
  simpa only [u,map_sub,map_add,map_smul,hd,smul_eq_mul,mul_one] using ht

end Axis

section Best

open Finset

variable {d : ℕ} {A : Type*} {S : Finset A} {f : A → Address d} {T : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {R M N r : ℝ} {v : J → E} {x : A → E}

/-- Maximization is over subsets of a finite set of atoms. The test
depends on the measured direction alone. -/
theorem best (S : Finset A) (v : E) (x : A → E) (R r : ℝ) (hN : 0 ≤ N)
    (p : Finset A → ℝ) :
    ∃ F ⊆ S, Narrow x v R N r F ∧ ∀ U ⊆ S, Narrow x v R N r U → p U ≤ p F := by
  classical
  let Z := S.powerset.filter (Narrow x v R N r)
  have hZ : Z.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (Finset.empty_subset _),empty_narrow _ _ _ _ hN⟩⟩
  obtain ⟨F,hF,h⟩ := exists_max_image Z p hZ
  obtain ⟨ht,hl⟩ := mem_filter.mp hF
  exact ⟨F,mem_powerset.mp ht,hl,
    fun U hu h' ↦ h U (mem_filter.mpr ⟨mem_powerset.mpr hu,h'⟩)⟩

/-- For every tuple of directions there is a covering by short lists.
This implies that a whole patch of directions is good for the same
individually chosen tests. -/
theorem rich_patch [NeZero d] (hR : 0 ≤ R) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (P : Fin d → Set J) (hu : ∀ e : Fin d → J, (∀ i, e i ∈ P i) → Dual (v ∘ e) M)
    (hs : (S.card : ℝ) < T^d) (x : A → E)
    (p : Finset A → ℝ)
    (hsub : ∀ l : Fin d → Finset A, (∀ a ∈ S, ∃ i, a ∈ l i) → p S ≤ ∑ i, p (l i)) :
    ∃ g : J → Finset A,
      (∀ j, g j ⊆ S ∧ Narrow x (v j) R (budget d T M R) (M*R+1) (g j)) ∧
      ∃ i, ∀ j ∈ P i, p S ≤ d * p (g j) := by
  have hn : 0 ≤ budget d T M R := by unfold budget; positivity
  choose g hg hn' hmax using fun j ↦ best S (v j) x R (M*R+1) hn p
  refine ⟨g,fun j ↦ ⟨hg j,hn' j⟩,?_⟩
  by_contra! h
  choose e he hl using h
  obtain ⟨l,hd,hc⟩ := split_directions hR hM hT (hu e he) hs x
  have hh := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin d))
    (f := fun i ↦ (d:ℝ)*p (l i)) (g := fun _ ↦ p S) (fun i _ ↦
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (hmax _ _ (hd i).1 (hd i).2) (Nat.cast_nonneg d)) (hl i))
  rw [← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_left (hsub l hc) (Nat.cast_nonneg _))

lemma family_mass (μ : Measure Ω) [IsFiniteMeasure μ] (U : A → Set Ω)
    (l : Fin d → Finset A) (h : ∀ a ∈ S, ∃ i, a ∈ l i) :
    μ.real (⋃ a ∈ S, U a) ≤ ∑ i, μ.real (⋃ a ∈ l i, U a) := by
  apply le_trans _ (measureReal_biUnion_finset_le univ (fun i ↦ ⋃ a ∈ l i, U a))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  obtain ⟨a,ha,hy⟩ := mem_iUnion₂.mp hz
  obtain ⟨i,hi⟩ := h a ha
  exact mem_iUnion₂.mpr ⟨i,mem_univ _,mem_iUnion₂.mpr ⟨a,hi,hy⟩⟩

end Best

section Mixture

variable {Ω J C A : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [Countable C] {ν : Measure J}
    {μ : Measure Ω} [IsFiniteMeasure μ] {b : ℝ} {d : ℕ}

def cells (U : A → Set Ω) (S : Finset A) : Set Ω := ⋃ a ∈ S, U a

def retained (U : A → Set Ω) (g : J → Finset A) : Set (J × Ω) :=
  {z | z.2 ∈ cells U (g z.1)}

lemma cells_m {U : A → Set Ω} (hu : ∀ a, MeasurableSet (U a)) (S : Finset A) :
    MeasurableSet (cells U S) :=
  MeasurableSet.biUnion S.countable_toSet fun i _ ↦ hu i

lemma retained_m {U : A → Set Ω} (hu : ∀ a, MeasurableSet (U a)) (g : J → Finset A) :
    MeasurableSet (retained U g) := by
  have he : retained U g = ⋃ j, {j} ×ˢ cells U (g j) := by
    ext z
    simp [retained]
  rw [he]
  exact MeasurableSet.iUnion fun i ↦
    (measurableSet_singleton i).prod (cells_m hu (g i))

lemma patch_weight {U : A → Set Ω} {S : Finset A} {g : J → Finset A}
    (hu : ∀ a, MeasurableSet (U a)) {P : Set J} (hν : ENNReal.ofReal b ≤ ν P)
    (h : ∀ j ∈ P, μ.real (cells U S) ≤ d * μ.real (cells U (g j))) :
    ENNReal.ofReal b * μ (cells U S) ≤ d * (ν.prod μ) (retained U g) := by
  have hp : MeasurableSet P := Set.to_countable P |>.measurableSet
  rw [Measure.prod_apply (retained_m hu g),
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply le_trans (mul_le_mul_of_nonneg_right hν (zero_le _))
  rw [mul_comm,← lintegral_indicator_const hp]
  apply lintegral_mono
  intro j
  by_cases hj : j ∈ P
  · rw [Set.indicator_of_mem hj]
    have he := ENNReal.ofReal_le_ofReal (h j hj)
    rwa [ofReal_measureReal,ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast,ofReal_measureReal] at he
  rw [Set.indicator_of_notMem hj]
  exact zero_le _

end Mixture

section Patches

variable {Ω J C A : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [Countable C] {ν : Measure J}
    {μ : Measure Ω} [IsFiniteMeasure μ] {b : ℝ} {d : ℕ}

variable {U : C → A → Set Ω} {S : C → Finset A} {g : C → J → Finset A}

def capture (U : C → A → Set Ω) (g : C → J → Finset A) : Set (J × Ω) :=
  ⋃ c, retained (U c) (g c)

theorem capture_m (hu : ∀ c a, MeasurableSet (U c a)) (g : C → J → Finset A) :
    MeasurableSet (capture U g) :=
  MeasurableSet.iUnion fun c ↦ retained_m (hu c) _

theorem many_patches (hu : ∀ c a, MeasurableSet (U c a))
    (hd : Pairwise (Function.onFun Disjoint (fun c ↦ cells (U c) (S c))))
    (hg : ∀ c j, g c j ⊆ S c)
    (hp : ∀ c, ∃ P : Set J, ENNReal.ofReal b ≤ ν P ∧
      ∀ j ∈ P, μ.real (cells (U c) (S c)) ≤ d * μ.real (cells (U c) (g c j))) :
    ENNReal.ofReal b * μ (⋃ c, cells (U c) (S c)) ≤ d * (ν.prod μ) (capture U g) := by
  have he (c : C) {z : J × Ω} (hz : z ∈ retained (U c) (g c)) :
      z.2 ∈ cells (U c) (S c) := by
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨a,hg c _ ha,h⟩
  have hk : Pairwise (Function.onFun Disjoint (fun c ↦ retained (U c) (g c))) := by
    intro a a' ha
    exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      Set.disjoint_left.mp (hd ha) (he _ h₁) (he _ h₂)
  rw [measure_iUnion hd (fun c ↦ cells_m (hu c) _),capture,
    measure_iUnion hk (fun c ↦ retained_m (hu c) _),← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro c
  obtain ⟨_,hν,h⟩ := hp c
  exact patch_weight (hu c) hν h

end Patches

section Lists

variable {Ω J C A : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [Countable C] {ν : Measure J}
    {μ : Measure Ω} [IsFiniteMeasure μ] {b : ℝ} {d : ℕ}

variable {U : C → A → Set Ω} {S : C → Finset A}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R M T : ℝ} {v : C → J → E} {x : C → A → E}

/-- The lists are narrow in their own directions. The expected mass
is controlled under one independent draw of the direction. -/
theorem lists [NeZero d] (hR : 0 ≤ R) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (P : C → Fin d → Set J)
    (hν : ∀ c i, ENNReal.ofReal b ≤ ν (P c i))
    (hf : ∀ c, ∀ e : Fin d → J, (∀ i, e i ∈ P c i) → Dual (v c ∘ e) M)
    (hs : ∀ c, ((S c).card : ℝ) < T^d)
    (hu : ∀ c a, MeasurableSet (U c a))
    (hd : Pairwise (Function.onFun Disjoint (fun c ↦ cells (U c) (S c))))
    (μ : Measure Ω) [IsFiniteMeasure μ] (x : C → A → E) :
    ∃ g : C → J → Finset A,
      (∀ c j, g c j ⊆ S c ∧ Narrow (x c) (v c j) R (budget d T M R) (M*R+1) (g c j)) ∧
      MeasurableSet (capture U g) ∧
      ENNReal.ofReal b * μ (⋃ c, cells (U c) (S c)) ≤ d * (ν.prod μ) (capture U g) := by
  have h := fun c ↦ rich_patch hR hM hT (P c) (hf c) (hs c) (x c)
    (fun F ↦ μ.real (cells (U c) F)) (family_mass μ (U c))
  choose g hg hp using h
  refine ⟨g,hg,capture_m hu g,many_patches hu hd (fun c j ↦ (hg c j).1) ?_⟩
  intro c
  obtain ⟨i,hi⟩ := hp c
  exact ⟨P c i,hν c i,hi⟩

end Lists

end LocalTest.Masked.Directions
end
