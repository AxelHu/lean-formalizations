module
public import TriplePrice.TiltEnvelope
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A : Type*} [Fintype A] [Fintype V]

def laws (A : Type*) [Fintype A] : Set (A → ℝ) :=
  Set.Icc 0 1 ∩ {ξ | ∑ a, ξ a = 1}

def center (z : A → V → ℝ) (ξ : A → ℝ) (j : V) := ∑ a, ξ a * z a j
def content (m ξ : A → ℝ) := ∑ a, ξ a * m a

theorem continuous_content (m : A → ℝ) : Continuous (content m) :=
  continuous_finsetSum _ (fun a _ => (continuous_apply a).mul continuous_const)

omit [Fintype V] in
theorem continuous_center (z : A → V → ℝ) : Continuous (center z) :=
  continuous_pi fun _ => continuous_finsetSum _ (fun a _ =>
    (continuous_apply a).mul continuous_const)

theorem continuous_error (z : A → V → ℝ) (μ : V → ℝ) :
    Continuous (fun ξ => error (center z ξ) μ) := by
  apply continuous_finsetSum
  intro j _
  exact (((continuous_apply j).comp (continuous_center z)).sub continuous_const).abs

theorem laws_compact (A : Type*) [Fintype A] : IsCompact (laws A) :=
  isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ (fun a _ => continuous_apply a)) continuous_const)

def fibre (z : A → V → ℝ) (μ : V → ℝ) :=
  laws A ∩ {ξ | center z ξ = μ}

def roof (z : A → V → ℝ) (μ : V → ℝ) (m : A → ℝ) :=
  sSup (content m '' fibre z μ)

omit [Fintype V] in
theorem maximize {z : A → V → ℝ} {μ : V → ℝ} (hq : (fibre z μ).Nonempty)
    (m : A → ℝ) :
    (∃ ξ ∈ fibre z μ, content m ξ = roof z μ m) ∧
    ∀ ξ ∈ fibre z μ, content m ξ ≤ roof z μ m := by
  have hk : IsCompact (fibre z μ) :=
    (laws_compact A).inter_right (isClosed_eq (continuous_center z) continuous_const)
  obtain ⟨ξ,hξ,hx⟩ := hk.exists_isMaxOn hq (continuous_content m).continuousOn
  have hne : (content m '' fibre z μ).Nonempty := ⟨_,ξ,hξ,rfl⟩
  have hub : content m ξ ∈ upperBounds (content m '' fibre z μ) := by
    rintro _ ⟨η,hη,rfl⟩
    exact hx hη
  have hb : BddAbove (content m '' fibre z μ) := ⟨_,hub⟩
  have ha (η) (hη : η ∈ fibre z μ) : content m η ≤ roof z μ m :=
    le_csSup hb ⟨η,hη,rfl⟩
  exact ⟨⟨ξ,hξ,le_antisymm (ha _ hξ) (csSup_le hne hub)⟩,ha⟩

/-- Each block may use a different word to bound its content at each
place. Its empirical distribution lies in a compact simplex. The proof
also works at isolated attainable points and proper faces. -/
theorem above_roof {z : A → V → ℝ} {μ : V → ℝ} (hq : (fibre z μ).Nonempty)
    (m : A → ℝ) (ν : B → V → ℝ) {f : B → ℝ}
    (h : ∀ b, ∃ ξ ∈ laws A, center z ξ = ν b ∧ f b ≤ content m ξ) :
    Above (fun b => error (ν b) μ) f (roof z μ m) := by
  intro ε hε
  let T := laws A ∩ {ξ | roof z μ m + ε ≤ content m ξ}
  have ht : IsCompact T :=
    (laws_compact A).inter_right (isClosed_le continuous_const (continuous_content m))
  by_cases hn : T.Nonempty
  · obtain ⟨ξ,hξ,hmin⟩ := ht.exists_isMinOn hn (continuous_error z μ).continuousOn
    have hx : center z ξ ≠ μ := by
      intro he
      have h₁ : roof z μ m + ε ≤ content m ξ := hξ.2
      have h₂ := (maximize hq m).2 ξ ⟨hξ.1,he⟩
      linarith
    have hp := lt_of_le_of_ne (error_nonneg (center z ξ) μ)
      (Ne.symm (mt (error_zero _ _).mp hx))
    refine ⟨_,hp,?_⟩
    intro b hb
    obtain ⟨η,hη,he,hb'⟩ := h b
    by_contra! hf
    have hu : η ∈ T := ⟨hη, hf.le.trans hb'⟩
    change error (ν b) μ < _ at hb
    rw [← he] at hb
    exact (hmin hu).not_gt hb
  refine ⟨1,zero_lt_one,?_⟩
  intro b _
  obtain ⟨ξ,hξ,_,hb⟩ := h b
  by_contra! hf
  exact hn ⟨ξ,hξ,hf.le.trans hb⟩

end TriplePrice.Mean
