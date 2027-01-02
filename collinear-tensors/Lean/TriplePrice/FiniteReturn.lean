module
public import TriplePrice.GroundReturn

@[expose] public section
noncomputable section
namespace TriplePrice.Profile
open Matrix Pin
open scoped Matrix

variable {K E σ J : Type*} [Field K] [Field E] [Algebra (MvPolynomial σ K) E]
    [Fintype J] [DecidableEq J] {w : Value K} {W : Value E}

theorem ground_table (σ K : Type*) [Field K] [Algebra (MvPolynomial σ K) E]
    [IsFractionRing (MvPolynomial σ K) E] (S : Finset (Matrix J J E)) :
    ∃ T : Finset (Matrix J J K),
      ∀ (w : Value K) (W : Value E) (ω : (σ →₀ ℕ) → ℝ), Gauss w W ω →
        ∀ G : Chart E J, G.C ∈ S → ∃ X : Chart K J, X.C ∈ T ∧ Restricts σ w W G X := by
  classical
  let F := S.filter fun C => C.det ≠ 0
  choose t ht using fun C : F =>
    restrict_gauss σ K C.val (Finset.mem_filter.mp C.property).2
  refine ⟨Finset.univ.biUnion t,?_⟩
  intro w W ω hg G hG
  let C : F := ⟨G.C,Finset.mem_filter.mpr ⟨hG,G.nz⟩⟩
  obtain ⟨Y,hY,hu,u,he⟩ := ht C w W ω hg G.a
  exact ⟨⟨Y,hu,u⟩,Finset.mem_biUnion.mpr ⟨C,Finset.mem_univ _,hY⟩,he⟩

variable {I D : Type*} [Fintype I] [Fintype D]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)] [∀ i, OrderTop (A i)]
    {r : D → Type*} [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]


/-- Transfer every approximable arrow to the particular charts selected
by the finite table. -/
theorem on_given_charts [IsFractionRing (MvPolynomial σ K) E] {ω : (σ →₀ ℕ) → ℝ}
    (hg : Gauss w W ω) (G : (i : D) → Chart E (r i))
    (Y : (i : D) → Chart K (r i)) (hy : ∀ i, Restricts σ w W (G i) (Y i))
    (e : D × Bool → I) (he : Function.Injective e)
    (h x : (i : I) → A i → ℝ) (hh : ∀ i j, 1 ≤ h i j) (hx : ∀ i, Monotone (x i)) :
      ∀ {H L : Type} [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
        (s : H → D) (t : L → D) (a : H → ℝ) (b : L → ℝ)
        (F : Matrix ((i : L) × r (t i)) ((j : H) × r (s j)) K)
        (i : I) (j : A i) (k : ℕ),
        (∀ ε : ℝ, 0 < ε → ∃ T : Approx σ w W G e h x ε,
          Chart.bound w (Chart.assemble T.U s a) (Chart.assemble T.U t b) F k
            (initialSum (T.y i) j)) →
        Chart.bound w (Chart.assemble Y s a) (Chart.assemble Y t b) F k (initialSum (x i) j) := by
  obtain ⟨X,hr,hb⟩ := exact_return hg G e he h x hh hx
  intro H L _ _ _ _ s t a b F i j k hA
  have hxy (u : D) : (X u).includes (Y u) w 0 := by
    intro z v hv
    rw [sub_zero]
    exact (hy u z v).mp ((hr u z v).mpr hv)
  have hyx (u : D) : (Y u).includes (X u) w 0 := by
    intro z v hv
    rw [sub_zero]
    exact (hr u z v).mp ((hy u z v).mpr hv)
  simpa only [mul_zero,sub_zero] using Chart.transport (hb s t a b F i j k hA)
    (Chart.includes_assemble hyx s a) (Chart.includes_assemble hxy t b)

end TriplePrice.Profile
