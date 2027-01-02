module
public import TriplePrice.MatrixPrefix
public import TriplePrice.AdelicMap

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


open Profile LinearMap Corner Pin

omit [FiniteDimensional K W] in
theorem carries_of_prefixes {n : ℕ} {F G : Steps K W} {C : Basis (Fin n) K W}
    {a b s : Fin n → ℝ} (ha : F.Splits C a) (hb : G.Splits C b)
    (hm : Monotone (fun j => b j - a j)) (hs : ∀ j, 0 ≤ s j)
    (hp : ∀ j, initialSum s j ≤ initialSum (fun j => b j - a j) j) :
    Carries F G LinearMap.id := by
  intro u z h
  apply (hb u z).mpr
  intro j hj
  have hz := (ha u z).mp h j hj
  by_contra! hneg
  have h₀ : 0 ≤ initialSum s j := sum_nonneg (fun k _ => by split; exact hs k; exact le_rfl)
  have h₁ : initialSum (fun k => b k - a k) j < 0 := by
    unfold initialSum
    refine sum_neg' (fun k _ => ?_) ⟨j, mem_univ j, ?_⟩
    · split
      · rename_i h
        exact (hm h).trans (sub_nonpos.mpr (hneg.le.trans hz))
      · exact le_rfl
    rw [ite_eq_left le_rfl]
    exact sub_neg.mpr (hneg.trans_le hz)
  exact (h₀.trans (hp j)).not_gt h₁

/-- Comparison for an arbitrary linear map, stated on the actual
rational minors of that map. The global steps do not depend on the arrow.
Each use may choose any splitting bases for these same two steps. -/
theorem physical (D : Degree K X) (E : Degree K Y) (A : X →ₗ[K] Y) :
    let J := Fin (finrank K (LinearMap.range A))
    let p := A.rangeRestrict
    let i := (LinearMap.range A).subtype
    ∃ (B : Basis J K (LinearMap.range A)) (a b : J → ℝ),
      (D.projection p A.surjective_rangeRestrict).Splits B a ∧
      (E.intersection i (LinearMap.range A).subtype_injective).Splits B b ∧
      Monotone (fun j => b j - a j) ∧
      ∀ {V : Type*} [Fintype V] {R : V → Type*} [∀ v, Field (R v)]
        (w : V → ℝ) (_ : ∀ v, 0 ≤ w v) (L : ∀ v, Local (R v) a b),
        Volumes (D.quotient p) B a b (mean w (fun v => (L v).f)) →
        Volumes (E.induced i) B b a (mean w (fun v => (L v).g)) →
        ((∀ v j, 0 ≤ (L v).s j) → Carries D.steps E.steps A) ∧
        ∀ {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
          (X₀ : Basis I K X) (Y₀ : Basis N K Y) (x : I → ℝ) (y : N → ℝ),
          D.steps.Splits X₀ x → E.steps.Splits Y₀ y → ∀ k : J,
          Lower (zeroValue K) (toMatrix X₀ Y₀ A) y x (k.val+1)
            (initialSum (mean w (fun v => (L v).s)) k) := by
  intro J p i
  have hp : Function.Surjective p := A.surjective_rangeRestrict
  have hi : Function.Injective i := (LinearMap.range A).subtype_injective
  obtain ⟨B,a,b,ha,hb,hm,h⟩ := comparison D E p hp i hi
  refine ⟨B,a,b,ha,hb,hm,?_⟩
  intro V _ R _ w hw L hx hy
  have hpre := h w hw L hx hy
  constructor
  · intro h₀ u z hz
    have hs : ∀ j, 0 ≤ mean w (fun v => (L v).s) j :=
      fun j => sum_nonneg fun v _ => mul_nonneg (hw v) (h₀ v j)
    have hu := carries_of_prefixes ha hb hm hs hpre
    exact hu u (p z) ⟨z,hz,rfl⟩
  intro I N _ _ _ _ X₀ Y₀ x y hX hY k
  exact (matrix_prefix D E p hp i hi hX hY ha hb hm k _).mpr (hpre k)

end TriplePrice.Flags
