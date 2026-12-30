import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Choose
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic

/-! ### StopMarkers -/

noncomputable section

open Set Filter
open scoped Topology

namespace FlagRecovery.Stopped

namespace Markers

open scoped Classical

def windows (S : Set ℕ) (n : ℕ) := (Finset.range n).filter (· ∈ S)

lemma mem {i n : ℕ} {S : Set ℕ} : i ∈ windows S n ↔ i < n ∧ i ∈ S := by
  simp [windows]

def Separate (e : ℕ → ℕ) (S : Set ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → e i ≤ j

/-- Every eligible interval either starts a selected one or is
blocked by a later selected start strictly before its end. -/
structure Greedy (e : ℕ → ℕ) (C H : Set ℕ) : Prop where
  eligible : H ⊆ C
  separate : Separate e H
  blocked : ∀ i ∈ C, ∃ j ∈ H, i ≤ j ∧ j < e i

variable {e : ℕ → ℕ} {S C H : Set ℕ}

lemma charge (h : Greedy e C H) (hs : S ⊆ C) (hd : Separate e S) (n : ℕ) :
    (windows S n).card ≤ (windows H n).card + 1 := by
  have hb (i : ℕ) : ∃ j, i ∈ S → j ∈ H ∧ i ≤ j ∧ j < e i := by
    by_cases hi : i ∈ S
    · obtain ⟨j,hj,hu⟩ := h.blocked i (hs hi)
      exact ⟨j,fun _ ↦ ⟨hj,hu⟩⟩
    exact ⟨0,fun hi' ↦ (hi hi').elim⟩
  choose r hr using hb
  let f := fun i ↦ min (r i) n
  have ho {i j} (hi : i ∈ windows S n) (hj : j ∈ windows S n) (hij : i < j) :
      f i < f j := by
    obtain ⟨_,hi'⟩ := mem.mp hi
    obtain ⟨hj,hj'⟩ := mem.mp hj
    have hu := (hr i hi').2.2.trans_le (hd i hi' j hj' hij)
    exact ((min_le_left _ n).trans_lt hu).trans_le (le_min (hr j hj').2.1 hj.le)
  refine le_trans (b := (insert n (windows H n)).card) ?_ (Finset.card_insert_le _ _)
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    by_cases hu : r i < n
    · exact Finset.mem_insert_of_mem (by
        rw [show f i = r i from min_eq_left hu.le]
        exact mem.mpr ⟨hu,(hr _ (mem.mp hi).2).1⟩)
    exact Finset.mem_insert.mpr (Or.inl (min_eq_right (not_lt.mp hu)))
  intro i hi j hj he
  exact le_antisymm (le_of_not_gt (fun h ↦ (ho hj hi h).ne he.symm))
    (le_of_not_gt fun h ↦ (ho hi hj h).ne he)

end Markers

end FlagRecovery.Stopped
end

/-! ### StopIncrement -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

namespace Markers

variable {e : ℕ → ℕ} {C C' H H' I : Set ℕ}

lemma cost_of_new (h : Greedy e C H) (h' : Greedy e C' H') (n : ℕ) :
    (windows H' n).card ≤ (windows H n).card + 1 + (windows (C' \ C) n).card := by
  have hs : Separate e (H' ∩ C) :=
    fun i hi j hj ↦ h'.separate i hi.1 j hj.1
  have ha := charge h (inter_subset_right (s := H') (t := C)) hs n
  have hu : windows H' n ⊆ windows (H' ∩ C) n ∪ windows (C' \ C) n := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem.mp hi
    by_cases hm : i ∈ C
    · exact Finset.mem_union_left _ (mem.mpr ⟨hi,hj,hm⟩)
    exact Finset.mem_union_right _ (mem.mpr ⟨hi,h'.eligible hj,hm⟩)
  exact (Finset.card_le_card hu).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ha _))

lemma gain_of_isolated (h : Greedy e C H) (h' : Greedy e C' H') (hc : C ⊆ C')
    (hi : I ⊆ C' \ C) (hs : Separate e (H ∪ I)) (n : ℕ) :
    (windows H n).card + (windows I n).card ≤ (windows H' n).card + 1 := by
  have hd : Disjoint (windows H n) (windows I n) := Finset.disjoint_left.mpr
    fun _ h₁ h₂ ↦ (hi (mem.mp h₂).2).2 (h.eligible (mem.mp h₁).2)
  have he : windows H n ∪ windows I n = windows (H ∪ I) n := by
    ext i
    simp only [Finset.mem_union,mem,mem_union,and_or_left]
  rw [← Finset.card_union_of_disjoint hd,he]
  exact charge h' (union_subset (h.eligible.trans hc) (fun _ hx ↦ (hi hx).1)) hs n

end Markers

end FlagRecovery.Stopped
end

/-! ### StopCount -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory


namespace Markers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Only the single-site intensities are needed. -/
def Intensity (μ : Measure Ω) (S : Ω → Set ℕ) (x : ℝ) :=
  ∀ i, MeasurableSet {w | i ∈ S w} ∧ μ.real {w | i ∈ S w} = x

def total (n : ℕ) (S : Ω → Set ℕ) (w : Ω) : ℝ := (windows (S w) n).card

lemma Intensity.average {S : Ω → Set ℕ} {x : ℝ} (h : Intensity μ S x) (n : ℕ) :
    Integrable (total n S) μ ∧ (∫ w, total n S w ∂μ) = n * x := by
  classical
  let F := fun i ↦ {w | i ∈ S w}.indicator (fun _ ↦ (1:ℝ))
  have hi (i) : Integrable (F i) μ := (integrable_const _).indicator (h i).1
  have he (i) : (∫ w, F i w ∂μ) = x := by
    unfold F
    rw [integral_indicator_const _ (h i).1,(h i).2,smul_eq_mul,mul_one]
  have eq : total n S = fun w ↦ ∑ i ∈ Finset.range n, F i w := by
    ext w
    refine (Finset.natCast_card_filter (R := ℝ) (fun i ↦ i ∈ S w) (Finset.range n)).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S w <;> simp [F,hi]
  rw [eq]
  refine ⟨integrable_finset_sum _ (fun i _ ↦ hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ ↦ hi i)]
  simp [he]

lemma per_site {x y : ℝ} (h : ∀ n : ℕ, n * x ≤ n * y + 1) : x ≤ y := by
  by_contra! h'
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (x-y))
  have h0 := (div_lt_iff₀ (sub_pos.mpr h')).mp hn
  linarith only [h n,h0]

end Markers

end FlagRecovery.Stopped
end

/-! ### StopDensity -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory

namespace Markers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {e : Ω → ℕ → ℕ} {H H' C C' I : Ω → Set ℕ} {x x' c : ℝ}

lemma more (he : ∀ᵐ w ∂μ, Greedy (e w) (C w) (H w))
    (he' : ∀ᵐ w ∂μ, Greedy (e w) (C' w) (H' w))
    (hx : Intensity μ H x) (hx' : Intensity μ H' x')
    (hc : Intensity μ (fun w ↦ C' w \ C w) c) : x' ≤ x + c := by
  refine per_site fun n ↦ ?_
  obtain ⟨hi,hu⟩ := hx.average n
  obtain ⟨hi',hu'⟩ := hx'.average n
  obtain ⟨hh,hh'⟩ := hc.average n
  let f := fun w ↦ total n H w + 1 + total n (fun u ↦ C' u \ C u) w
  have hf : total n H' ≤ᵐ[μ] f := by
    filter_upwards [he,he'] with w hw hw'
    unfold f total
    exact_mod_cast cost_of_new hw hw' n
  have h1 : Integrable (fun w ↦ total n H w + 1) μ := hi.add (integrable_const _)
  have h := integral_mono_ae hi' (h1.add hh) hf
  change (∫ w, total n H' w ∂μ) ≤ ∫ w, f w ∂μ at h
  unfold f at h
  rw [integral_add h1 hh,integral_add hi (integrable_const _),hh',hu,hu'] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith only [h]

lemma gain (he : ∀ᵐ w ∂μ, Greedy (e w) (C w) (H w))
    (he' : ∀ᵐ w ∂μ, Greedy (e w) (C' w) (H' w))
    (hx : Intensity μ H x) (hx' : Intensity μ H' x') (hc : Intensity μ I c)
    (h : ∀ᵐ w ∂μ, C w ⊆ C' w ∧ I w ⊆ C' w \ C w ∧ Separate (e w) (H w ∪ I w)) :
    x + c ≤ x' := by
  refine per_site fun n ↦ ?_
  obtain ⟨hi,hu⟩ := hx.average n
  obtain ⟨hi',hu'⟩ := hx'.average n
  obtain ⟨hh,hh'⟩ := hc.average n
  have hf : (fun w ↦ total n H w + total n I w) ≤ᵐ[μ] fun w ↦ total n H' w + 1 := by
    filter_upwards [he,he',h] with w hw hw' h'
    unfold total
    exact_mod_cast gain_of_isolated hw hw' h'.1 h'.2.1 h'.2.2 n
  have h1 : Integrable (fun w ↦ total n H w + total n I w) μ := hi.add hh
  have h2 : Integrable (fun w ↦ total n H' w + 1) μ := hi'.add (integrable_const _)
  have hm := integral_mono_ae h1 h2 hf
  rw [integral_add hi hh,integral_add hi' (integrable_const _),hh',hu,hu'] at hm
  simpa only [mul_add,integral_const,probReal_univ,one_smul] using hm

end Markers

end FlagRecovery.Stopped
end

/-! ### StopTune -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

namespace Markers

lemma crossing (F : ℕ → ℝ) (m : ℕ) (c u : ℝ) (hc : 0 ≤ c)
    (h₀ : F 0 ≤ u) (hm : u ≤ F m)
    (h : ∀ i < m, F (i+1) ≤ F i + c) :
    ∃ i ≤ m, F i ≤ u ∧ u ≤ F i + c := by
  induction m with
  | zero => exact ⟨0,le_rfl,h₀,hm.trans (le_add_of_nonneg_right hc)⟩
  | succ m ih =>
    rcases le_total u (F m) with hu | hu
    · obtain ⟨i,hi,hl,hr⟩ := ih hu (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
      exact ⟨i,hi.trans (Nat.le_succ _),hl,hr⟩
    exact ⟨m,Nat.le_succ _,hu,hm.trans (h m m.lt_succ_self)⟩

variable {X : Type*} {m : ℕ} {c r u : ℝ}

/-- Finite libraries suffice. Each level has m possible additions.
One addition costs at most the mesh of that level. The complete
level raises the value by at least half the total mesh. -/
theorem tune (legal : ℕ → Set X) (F : X → ℝ) (add : ℕ → X → ℕ → X)
    {x₀ : X} (hx₀ : x₀ ∈ legal 0) (hf₀ : F x₀ = 0)
    (hc : 0 < c) (hr : 0 < r) (hscale : 2 ≤ m * r)
    (hu : 0 ≤ u) (hcap : u ≤ (m : ℝ) / 2 * c)
    (next : ∀ n x, x ∈ legal n → ∀ i ≤ m, add n x i ∈ legal (n+1))
    (start : ∀ n x, x ∈ legal n → F (add n x 0) = F x)
    (step : ∀ n x, x ∈ legal n → ∀ i < m, F (add n x (i+1)) ≤ F (add n x i) + c * r^n)
    (full : ∀ n x, x ∈ legal n → F x + (m : ℝ) / 2 * (c * r^n) ≤ F (add n x m)) (n : ℕ) :
    ∃ x ∈ legal (n+1), F x ≤ u ∧ u ≤ F x + c * r^n := by
  have reach (i : ℕ) (x) (hx : x ∈ legal i)
      (ha : F x ≤ u) (hb : u ≤ F x + (m : ℝ) / 2 * (c * r^i)) :
      ∃ y ∈ legal (i+1), F y ≤ u ∧ u ≤ F y + c * r^i := by
    obtain ⟨j,hj,hl,hh⟩ := crossing (fun j ↦ F (add i x j)) m (c * r^i) u (by positivity)
      ((start i x hx).le.trans ha) (hb.trans (full i x hx)) (step i x hx)
    exact ⟨add i x j,next i x hx j hj,hl,hh⟩
  induction n with
  | zero =>
    apply reach 0 x₀ hx₀
    · rwa [hf₀]
    simpa [hf₀] using hcap
  | succ n ih =>
    obtain ⟨x,hx,ha,hb⟩ := ih
    refine reach _ x hx ha (hb.trans (add_le_add le_rfl ?_))
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hscale (show 0 ≤ c * r^n by positivity)]

end Markers

end FlagRecovery.Stopped
end

/-! ### StopLibrary -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory

namespace Markers

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {c r u : ℝ}

/-- From stationary finite libraries to any small target intensity, from below.
No monotonicity of the sets of selected intervals is assumed. -/
theorem libraries (legal : ℕ → Set X) (add : ℕ → X → ℕ → X)
    (e : Ω → ℕ → ℕ) (C H : X → Ω → Set ℕ) (F : X → ℝ)
    (select : ∀ n x, x ∈ legal n → ∀ᵐ w ∂μ, Greedy (e w) (C x w) (H x w))
    (freq : ∀ n x, x ∈ legal n → Intensity μ (H x) (F x))
    {x₀ : X} (hx₀ : x₀ ∈ legal 0) (hf₀ : F x₀ = 0)
    (hc : 0 < c) (hr : 0 < r) (hr' : r < 1) (hscale : 2 ≤ m * r)
    (hu : 0 ≤ u) (hcap : u ≤ (m : ℝ) / 2 * c)
    (next : ∀ n x, x ∈ legal n → ∀ i ≤ m, add n x i ∈ legal (n+1))
    (start : ∀ n x, x ∈ legal n → add n x 0 = x)
    (newType : ∀ n x, x ∈ legal n → ∀ i < m,
      Intensity μ (fun w ↦ C (add n x (i+1)) w \ C (add n x i) w) (c * r^n))
    (separated : ∀ n x, x ∈ legal n → ∃ I : Ω → Set ℕ, ∃ b : ℝ,
      (m : ℝ) / 2 * (c * r^n) ≤ b ∧ Intensity μ I b ∧
        ∀ᵐ w ∂μ, C x w ⊆ C (add n x m) w ∧ I w ⊆ C (add n x m) w \ C x w ∧
          Separate (e w) (H x w ∪ I w)) :
    ∃ seq : ℕ → X, (∀ n, seq n ∈ legal (n+1) ∧ F (seq n) ≤ u) ∧
      Tendsto (fun n ↦ F (seq n)) atTop (𝓝 u) := by
  have step (n x) (hx : x ∈ legal n) (i) (hi : i < m) :
      F (add n x (i+1)) ≤ F (add n x i) + c * r^n := by
    have ha := next n x hx i hi.le
    have hb := next n x hx (i+1) hi
    exact more (select _ _ ha) (select _ _ hb) (freq _ _ ha) (freq _ _ hb)
      (newType n x hx i hi)
  have full (n x) (hx : x ∈ legal n) :
      F x + (m : ℝ) / 2 * (c * r^n) ≤ F (add n x m) := by
    obtain ⟨I,b,hb,hi,hs⟩ := separated n x hx
    have ha := next n x hx m le_rfl
    exact (add_le_add le_rfl hb).trans
      (gain (select _ _ hx) (select _ _ ha) (freq _ _ hx) (freq _ _ ha) hi hs)
  choose seq hs using tune legal F add hx₀ hf₀ hc hr hscale hu hcap next
    (fun n x hx ↦ congrArg F (start n x hx)) step full
  refine ⟨seq,fun n ↦ ⟨(hs n).1,(hs n).2.1⟩,?_⟩
  have ht : Tendsto (fun n : ℕ ↦ u - c * r^n) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).sub
      ((tendsto_const_nhds (x := c)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n ↦ sub_le_iff_le_add.mpr (hs n).2.2) (fun n ↦ (hs n).2.1)

end Markers

end FlagRecovery.Stopped
end
