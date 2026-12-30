module
public import CommutingLifts.LieVerticesAmbient

/-!
# The induction function space and the two explicit splitting maps
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

open MonoidAlgebra MulAction

variable {K G U W : Type} [Field K] [Group G] {P : Subgroup G}
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] [AddCommGroup W] [Module K W]
    [Module (MonoidAlgebra K P) W] [IsScalarTower K (MonoidAlgebra K P) W]

/-- Induction in its function realization. -/
def indSpace (K : Type) [Field K] (P : Subgroup G) (W : Type)
    [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K P) W]
    [IsScalarTower K (MonoidAlgebra K P) W] : Submodule K (G → W) where
  carrier := {f | ∀ (g : G) (p : P), f (g * p.val) = of K P p⁻¹ • f g}
  add_mem' := by
    intro f h hf hh g p
    exact (congrArg₂ (· + ·) (hf g p) (hh g p)).trans (smul_add _ _ _).symm
  zero_mem' := fun g p => (smul_zero (of K P p⁻¹)).symm
  smul_mem' k f hf g p := (congrArg (k • ·) (hf g p)).trans (smul_comm k _ _)

def shift (g : G) (f : indSpace K P W) : indSpace K P W :=
  ⟨fun h => f.val (g⁻¹ * h), by
    intro h p
    dsimp only
    rw [← mul_assoc]
    exact f.property _ _⟩

/-- A direct summand of the actual function module. -/
def InInduction (K : Type) [Field K] (P : Subgroup G) (U W : Type)
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K P) W]
    [IsScalarTower K (MonoidAlgebra K P) W] : Prop :=
  ∃ (i : U →ₗ[K] indSpace K P W) (r : indSpace K P W →ₗ[K] U),
    (∀ g x, i (of K G g • x) = shift g (i x)) ∧
    (∀ g f, r (shift g f) = of K G g • r f) ∧ ∀ x, r (i x) = x

def coind (r : U →ₗ[K] W) (hr : ∀ (p : P) x, r (of K G p.val • x) = of K P p • r x) :
    U →ₗ[K] indSpace K P W :=
  (LinearMap.pi (fun g => r.comp (act K G U g⁻¹))).codRestrict _ (by
    intro x g p
    change r (of K G (g * p.val)⁻¹ • x) = of K P p⁻¹ • r (of K G g⁻¹ • x)
    rw [mul_inv_rev, map_mul, mul_smul]
    exact hr p⁻¹ _)

variable {i : W →ₗ[K] U}

def atCoset (i : W →ₗ[K] U) (q : G ⧸ P) : indSpace K P W →ₗ[K] U :=
  (act K G U (rep q)).comp (i.comp ((LinearMap.proj (rep q)).comp (indSpace K P W).subtype))

theorem atCoset_mk (hi : ∀ (p : P) w, i (of K P p • w) = of K G p.val • i w)
    (g : G) (f : indSpace K P W) :
    atCoset i (g : G ⧸ P) f = of K G g • i (f.val g) := by
  let p : P := ⟨_, difference (P := P) g⟩
  have he : rep (g : G ⧸ P) = g * p.val := by simp [p]
  change of K G (rep (g : G ⧸ P)) • i (f.val (rep (g : G ⧸ P))) = _
  rw [he, f.property, hi, ← mul_smul, ← map_mul, Subgroup.coe_inv, mul_inv_cancel_right]

variable [Fintype G]

theorem coind_split (i : W →ₗ[K] U) (r : U →ₗ[K] W)
    (hi : ∀ (p : P) w, i (of K P p • w) = of K G p.val • i w)
    (hr : ∀ (p : P) x, r (of K G p.val • x) = of K P p • r x)
    (hs : ∑ q : G ⧸ P, rep q • i.comp r = 1) :
    InInduction K P U W := by
  refine ⟨coind r hr, ∑ q : G ⧸ P, atCoset i q, ?_, ?_, ?_⟩
  · intro g x
    apply Subtype.ext
    funext h
    change r (of K G h⁻¹ • of K G g • x) = r (of K G (g⁻¹ * h)⁻¹ • x)
    rw [← mul_smul, ← map_mul, mul_inv_rev, inv_inv]
  · intro g f
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum,
      ← Equiv.sum_comp (toPerm (β := G ⧸ P) g)]
    apply sum_congr rfl
    intro q _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change atCoset i ((g * a : G) : G ⧸ P) (shift g f) = _
    rw [atCoset_mk hi, atCoset_mk hi, map_mul, mul_smul]
    change _ • _ • i (f.val (g⁻¹ * (g * a))) = _
    rw [inv_mul_cancel_left]
  · intro x
    rw [LinearMap.sum_apply]
    have he := LinearMap.congr_fun hs x
    rw [LinearMap.sum_apply] at he
    exact he

end Actual

end LieVertices

end
end CommutingLifts
