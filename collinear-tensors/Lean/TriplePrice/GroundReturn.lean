module
public import TriplePrice.GaussRestriction
public import TriplePrice.HeightSums
public import TriplePrice.PinnedBounds

/-!
# Exact return for pinned Gauss trials

The limit chart is chosen before any of the approximating ground-field
trials, arrows, occurrence maps or shifts. No continuity of a split locus or
completeness of K is assumed.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile
open Matrix Pin
open scoped Matrix

variable {K E σ J : Type*} [Field K] [Field E] [Algebra (MvPolynomial σ K) E]
    [Fintype J] [DecidableEq J] {w : Value K} {W : Value E}

def Restricts (σ : Type*) [Algebra (MvPolynomial σ K) E] (w : Value K) (W : Value E)
    (G : Chart E J) (X : Chart K J) :=
  ∀ x c, G.cut W (constants σ E x) c ↔ X.cut w x c

/-- A common splitting matrix for the exact and approximate heights, tested
only on ground vectors. Its two lists of b-weights are b and b+d. -/
def Shared (σ : Type*) [Algebra (MvPolynomial σ K) E] (w : Value K) (W : Value E)
    (G : Chart E J) (U : Chart K J) (b d : J → ℝ) :=
  ∃ (M : Matrix J J E), M.det ≠ 0 ∧ ∀ (x : J → K) (c : ℝ),
    let y := M *ᵥ constants σ E x
    (G.cut W (constants σ E x) c ↔ ∀ i, y i ≠ 0 → c ≤ W.v (y i) - b i) ∧
    (U.cut w x c ↔ ∀ i, y i ≠ 0 → c ≤ W.v (y i) - (b i + d i))

theorem Shared.includes {G : Chart E J} {X U : Chart K J} {b d : J → ℝ}
    (hr : Restricts σ w W G X) (hs : Shared σ w W G U b d)
    {ε : ℝ} (hd : ∀ i, |d i| ≤ ε) :
    X.includes U w ε ∧ U.includes X w ε := by
  obtain ⟨M, _, h⟩ := hs
  constructor
  · intro x c hx
    apply (h x _).2.mpr
    intro i hi
    have ht := (h x c).1.mp ((hr x c).mpr hx) i hi
    linarith only [ht, (abs_le.mp (hd i)).2]
  · intro x c hx
    apply (hr x _).mp
    apply (h x _).1.mpr
    intro i hi
    have ht := (h x c).2.mp hx i hi
    linarith only [ht, (abs_le.mp (hd i)).1]

theorem restrict_chart [IsFractionRing (MvPolynomial σ K) E] {ω : (σ →₀ ℕ) → ℝ}
    (hg : Gauss w W ω) (G : Chart E J) : ∃ X : Chart K J, Restricts σ w W G X := by
  obtain ⟨_, h⟩ := restrict_gauss σ K G.C G.nz
  obtain ⟨C, _, hc, a, ha⟩ := h w W ω hg G.a
  exact ⟨⟨C, hc, a⟩, ha⟩

variable {I D : Type*} [Fintype I] [Fintype D]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)] [∀ i, OrderTop (A i)]
    {r : D → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]

/-- A genuine ground trial with its interpolating physical minors. Only the
defect of the *objective* is required to be small. -/
structure Approx (σ : Type*) [Algebra (MvPolynomial σ K) E]
    (w : Value K) (W : Value E) (G : (i : D) → Chart E (r i)) (e : D × Bool → I)
    (h x : (i : I) → A i → ℝ) (ε : ℝ) where
  U : (i : D) → Chart K (r i)
  y : (i : I) → A i → ℝ
  b : (i : D) → r i → ℝ
  d : (i : D) → r i → ℝ
  common : ∀ i, Shared σ w W (G i) (U i) (b i) (d i)
  path : Trace W e h x y b d
  near : defect h x y ≤ ε

/-- For the fixed exact trial G, a single choice of ground charts carries
every prefix of every arrow satisfying the ground approximation hypothesis.
Each application can use a different arrow, size, shifts and occurrence maps. -/
theorem exact_return [IsFractionRing (MvPolynomial σ K) E] {ω : (σ →₀ ℕ) → ℝ}
    (hg : Gauss w W ω) (G : (i : D) → Chart E (r i))
    (e : D × Bool → I) (he : Function.Injective e)
    (h x : (i : I) → A i → ℝ) (hh : ∀ i j, 1 ≤ h i j) (hx : ∀ i, Monotone (x i)) :
    ∃ X : (i : D) → Chart K (r i), (∀ i, Restricts σ w W (G i) (X i)) ∧
      ∀ {H L : Type} [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
        (s : H → D) (t : L → D) (a : H → ℝ) (b : L → ℝ)
        (F : Matrix ((i : L) × r (t i)) ((j : H) × r (s j)) K)
        (i : I) (j : A i) (k : ℕ),
        (∀ ε : ℝ, 0 < ε → ∃ T : Approx σ w W G e h x ε,
          Chart.bound w (Chart.assemble T.U s a) (Chart.assemble T.U t b) F k
            (initialSum (T.y i) j)) →
        Chart.bound w (Chart.assemble X s a) (Chart.assemble X t b) F k (initialSum (x i) j) := by
  choose X hr using fun i => restrict_chart hg (G i)
  refine ⟨X, hr, ?_⟩
  intro H L _ _ _ _ s t a b F i j k hA
  apply Chart.recover
  intro ε hε
  obtain ⟨T, ht⟩ := hA ε hε
  obtain ⟨hd, hp⟩ := T.path.estimates he hh hx T.near
  have hu (q : D) := Shared.includes (hr q) (T.common q) (hd q)
  refine ⟨Chart.assemble T.U s a, Chart.assemble T.U t b,
    Chart.includes_assemble (fun q => (hu q).1) s a,
    Chart.includes_assemble (fun q => (hu q).2) t b, ?_⟩
  intro u v hn
  exact (hp i j).trans (ht u v hn)

end TriplePrice.Profile
