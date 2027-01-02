module
public import TriplePrice.ImageVolume
public import Mathlib.LinearAlgebra.Prod

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


open LinearMap

def first (P : Submodule K (X × Y)) := P.comap (inl K X Y)
def second (P : Submodule K (X × Y)) := P.map (LinearMap.snd K X Y)

theorem size_parts (P : Submodule K (X × Y)) :
    size P = size (first P) + size (second P) := by
  have h := size_map_ker (LinearMap.snd K X Y) P
  rw [ker_snd, inf_comm, ← map_comap_eq, size_embedding (inl K X Y) inl_injective] at h
  exact h.symm.trans (add_comm _ _)

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem first_prod (P : Submodule K X) (Q : Submodule K Y) : first (P.prod Q) = P := by
  ext x
  change x ∈ P ∧ 0 ∈ Q ↔ x ∈ P
  exact and_iff_left Q.zero_mem

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem second_prod (P : Submodule K X) (Q : Submodule K Y) : second (P.prod Q) = Q := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · intro hy
    exact ⟨(0, y), ⟨P.zero_mem, hy⟩, rfl⟩

theorem size_prod (P : Submodule K X) (Q : Submodule K Y) :
    size (P.prod Q) = size P + size Q := by
  rw [size_parts, first_prod, second_prod]

namespace Degree

theorem shifted (D E : Degree K X) (c : ℝ)
    (h : ∀ P, E.value P = D.value P - c * size P) (u : ℝ) :
    E.step u = D.step (u+c) := by
  have he (P : Submodule K X) : E.score u P = D.score (u+c) P := by
    rw [score, score, h]
    ring
  apply le_antisymm
  · apply D.largest
    intro P
    rw [← he, ← he]
    exact E.optimal u _
  apply E.largest
  intro P
  rw [he, he]
  exact D.optimal (u+c) _

/-- The natural intersection/projection degree inequality and exact
additivity on split subspaces imply the direct sum rule for all ties. -/
theorem sum_steps (D : Degree K X) (E : Degree K Y) (G : Degree K (X × Y))
    (h : ∀ P, G.value P ≤ D.value (first P) + E.value (second P))
    (he : ∀ P Q, G.value (P.prod Q) = D.value P + E.value Q) (u : ℝ) :
    G.step u = (D.step u).prod (E.step u) := by
  have hub (P : Submodule K (X × Y)) :
      G.score u P ≤ D.score u (first P) + E.score u (second P) := by
    unfold score
    rw [size_parts]
    linarith only [h P]
  have heq : G.score u ((D.step u).prod (E.step u)) =
      D.score u (D.step u) + E.score u (E.step u) := by
    rw [score, he, size_prod, score, score]
    ring
  have hl : (D.step u).prod (E.step u) ≤ G.step u := by
    apply G.largest
    intro P
    rw [heq]
    exact (hub P).trans (add_le_add (D.optimal u _) (E.optimal u _))
  let P := G.step u
  have hge : D.score u (D.step u) + E.score u (E.step u) ≤
      D.score u (first P) + E.score u (second P) :=
    heq.ge.trans ((G.optimal u _).trans (hub P))
  have hD : first P ≤ D.step u := by
    apply D.largest
    intro Q
    linarith only [hge, D.optimal u Q, E.optimal u (second P)]
  have hE : second P ≤ E.step u := by
    apply E.largest
    intro Q
    linarith only [hge, E.optimal u Q, D.optimal u (first P)]
  have hd : size P ≤ size ((D.step u).prod (E.step u)) := by
    rw [size_parts, size_prod]
    unfold size
    exact_mod_cast Nat.add_le_add (finrank_mono hD) (finrank_mono hE)
  symm
  apply Submodule.eq_of_le_of_finrank_le hl
  unfold size at hd
  exact_mod_cast hd

end Degree
end TriplePrice.Flags
