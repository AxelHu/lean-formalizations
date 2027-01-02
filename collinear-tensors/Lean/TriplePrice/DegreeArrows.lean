module
public import TriplePrice.ImageVolume

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


/-- The induced linear map from P to the quotient by T, after dividing
by its kernel, is an isomorphism onto the image subspace. A contraction
at all places gives this determinant-degree inequality. -/
def Contractive (D : Degree K X) (E : Degree K Y) (A : X →ₗ[K] Y) :=
  ∀ (P : Submodule K X) (T : Submodule K Y),
    D.value P - D.value (P ⊓ T.comap A) ≤ E.value (P.map A ⊔ T) - E.value T

theorem size_subquotient (A : X →ₗ[K] Y) (P : Submodule K X) (T : Submodule K Y) :
    size P - size (P ⊓ T.comap A) = size (P.map A ⊔ T) - size T := by
  have h : (P ⊓ T.comap A).map A = P.map A ⊓ T := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hx'⟩
    · rintro ⟨⟨x,hx,rfl⟩,hx'⟩
      exact ⟨x,⟨hx,hx'⟩,rfl⟩
  have hk : LinearMap.ker A ≤ T.comap A := by
    intro x hx
    rw [mem_comap, LinearMap.mem_ker.mp hx]
    exact T.zero_mem
  have hm := size_map_ker A (P ⊓ T.comap A)
  rw [h, inf_assoc, inf_eq_right.mpr hk] at hm
  have hs : size (P.map A ⊔ T) + size (P.map A ⊓ T) = size (P.map A) + size T := by
    unfold size
    exact_mod_cast finrank_sup_add_finrank_inf_eq (P.map A) T
  linarith only [size_map_ker A P, hm, hs]

/-- A direct alternative to using the first prefix of an arrow. This works
with any collection of contractive maps between the same two spaces. -/
theorem carries_arrow {D : Degree K X} {E : Degree K Y} {A : X →ₗ[K] Y}
    (h : Contractive D E A) (u : ℝ) :
    (D.step u).map A ≤ E.step u := by
  let P := D.step u
  let T := E.step u
  have hs : D.score u (P ⊓ T.comap A) ≤ D.score u P := D.optimal _ _
  have ht : E.score u T ≤ E.score u (P.map A ⊔ T) := by
    unfold Degree.score at hs ⊢
    linarith only [hs, h P T, congrArg (fun r : ℝ => u * r) (size_subquotient A P T)]
  exact le_trans (show P.map A ≤ P.map A ⊔ T from le_sup_left)
    (E.largest u (fun Q => (E.optimal u Q).trans ht))

/-- For the fixed standard spaces it suffices that all subspaces have
nonpositive degree and that both extrema have degree zero. -/
def Standard (D : Degree K W) :=
  (∀ P, D.value P ≤ 0) ∧ D.value ⊥ = 0 ∧ D.value ⊤ = 0

theorem standard_low {D : Degree K W} (h : Standard D) {u : ℝ} (hu : u ≤ 0) :
    D.step u = ⊤ := by
  apply top_unique
  apply D.largest
  intro P
  have hs : size P ≤ size (⊤ : Submodule K W) := by
    unfold size
    exact_mod_cast finrank_mono le_top
  unfold Degree.score
  linarith only [h.1 P, h.2.2, mul_le_mul_of_nonpos_left hs hu]

theorem standard_high {D : Degree K W} (h : Standard D) {u : ℝ} (hu : 0 < u) :
    D.step u = ⊥ := by
  by_contra hn
  have hs : size (⊥ : Submodule K W) < size (D.step u) := by
    unfold size
    exact_mod_cast finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
  have ht := D.optimal u ⊥
  unfold Degree.score at ht
  linarith only [h.1 (D.step u), h.2.1, ht, mul_lt_mul_of_pos_left hs hu]

end TriplePrice.Flags
