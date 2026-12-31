module
public import CommutingLifts.LieVerticesOrbitTrace
public import CommutingLifts.LieVerticesMoving

/-!
# The additive relative-trace denominator in local permutation coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module
namespace LocalBasis.Term

variable {T X K : Type} [Group T] [MulAction T X] [Field K]

/-- Pointwise multiplication is used only to reuse the additive transfer. -/
@[instance_reducible]
def reindexing (T X K : Type) [Group T] [MulAction T X] [Field K] :
    MulSemiringAction T (X → K) where
  smul a x i := x (a⁻¹ • i)
  one_smul x := by funext i; change x ((1 : T)⁻¹ • i) = x i; rw [inv_one,one_smul]
  mul_smul g h x := by
    funext i
    change x ((g*h)⁻¹ • i) = x (h⁻¹ • g⁻¹ • i)
    rw [mul_inv_rev,mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

attribute [local instance] reindexing


def inv (T X K : Type) [Group T] [MulAction T X] [Field K] : Submodule K (X → K) where
  carrier := {v | ∀ (a : T) i, v (a • i) = v i}
  add_mem' := by
    intro v w hv hw a i
    exact congrArg₂ (· + ·) (hv a i) (hw a i)
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hv a i => congrArg (c • ·) (hv a i)

def readFixed (T X K : Type) [Group T] [MulAction T X] [Field K] :
    inv T X K →ₗ[K] (fixedPoints T X → K) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto : Function.Surjective (readFixed T X K) := by
  intro v
  let u (i : X) := if h : i ∈ fixedPoints T X then v ⟨i,h⟩ else 0
  have hu : u ∈ inv T X K := by
    intro a i
    by_cases h : i ∈ fixedPoints T X
    · rw [h a]
    have hn : a • i ∉ fixedPoints T X := by
      intro t
      have e : i = a • i := (inv_smul_smul a i).symm.trans (t a⁻¹)
      exact h (e.symm ▸ t)
    simp only [u,dite_eq_right hn,dite_eq_right h]
  exact ⟨⟨u,hu⟩,funext (fun i => show u i.val = v i by simp only [u,dite_eq_left i.property])⟩

variable [Fintype T]

def traces (T X K : Type) [Group T] [MulAction T X] [Field K] [Fintype T] :
    Submodule K (X → K) :=
  Submodule.span K {v | ∃ Q : Subgroup T, Q < ⊤ ∧
    ∃ u : invariantRing Q (X → K), (transfer Q u).val = v}

theorem contained : traces T X K ≤ inv T X K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨Q,_,u,rfl⟩ a i
  have h := congrFun (invariant (x := transfer Q u) a⁻¹) i
  change (transfer Q u).val (a⁻¹⁻¹ • i) = _ at h
  rwa [inv_inv] at h

theorem kills {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p T) (i : fixedPoints T X)
    {v : X → K} (hv : v ∈ traces T X K) : v i.val = 0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨Q,hQ,u,rfl⟩ := h
    change (∑ q : T ⧸ Q, translates u q) i.val = 0
    rw [Finset.sum_apply]
    apply Moving.no_fixed_sum hp _ (fun q => translates u q i.val)
    · intro a q
      rw [translates_family u a q]
      change translates u q (a⁻¹ • i.val) = _
      rw [i.property a⁻¹]
    · exact fun q t => no_fixed_proper hQ q (fun g => t g.val)
  | zero => rfl
  | add v w _ _ h k => simp [h,k]
  | smul c v _ h => simp [h]

end LocalBasis.Term

end LieVertices

end
end CommutingLifts
