module

public import CommutingLifts.LieVerticesMapInduceAssemble

/-!
# Pointwise change of coefficients between arbitrary ground rings
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R S G B C : Type} [CommRing R] [CommRing S] [Group G] {P : Subgroup G}
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module S C]
    (σ : Representation R P B) (τ : Representation S P C)
    (b : B →ₗ[ℤ] C) (hb : ∀ t x, b (σ t x) = τ t (b x))

/-- Additivity and compatibility with the subgroup action suffice to compare the
two function models, even when the coefficient rings have no specified map. -/
def induce : induced σ →ₗ[ℤ] induced τ where
  toFun x := ⟨fun t => b (x.val t),by
    intro p g
    exact (congrArg b (x.property p g)).trans (hb p _)⟩
  map_add' x y := by
    apply Subtype.ext
    funext t
    exact map_add b (x.val t) (y.val t)
  map_smul' r x := by
    apply Subtype.ext
    funext t
    exact map_zsmul b r (x.val t)

@[simp] theorem induce_apply (x : induced σ) (t : G) :
    (induce σ τ b hb x).val t = b (x.val t) := rfl

theorem induce_move (t : G) (x : induced σ) :
    induce σ τ b hb (act σ t x) = act τ t (induce σ τ b hb x) := rfl

theorem induce_seed (x : B) :
    induce σ τ b hb (seed σ x) = seed τ (b x) := by
  apply Subtype.ext
  funext t
  by_cases h : t ∈ P <;> simp [h,hb]

theorem induce_coordinates [Fintype G] (x : induced σ) :
    coordinates τ (induce σ τ b hb x) =
      LinearMap.piMap (fun _ : G ⧸ P => b) (coordinates σ x) := rfl

variable {A D : Type} [AddCommGroup A] [Module R A] [AddCommGroup D] [Module S D]
    (ρ : Representation R G A) (υ : Representation S G D)
    (a : A →ₗ[ℤ] D) (ha : ∀ t x, a (ρ t x) = υ t (a x))

include ha in
theorem frob_change [Fintype G] (u : B →ₗ[R] A) (v : C →ₗ[S] D)
    (h : ∀ x, v (b x) = a (u x)) (x : induced σ) :
    frob υ τ v (induce σ τ b hb x) = a (frob ρ σ u x) := by
  rw [frob_apply,frob_apply,map_sum]
  apply sum_congr rfl
  intro q _
  rw [induce_apply,h,ha]

end
end CommutingLifts.LieVertices.MapInduce
