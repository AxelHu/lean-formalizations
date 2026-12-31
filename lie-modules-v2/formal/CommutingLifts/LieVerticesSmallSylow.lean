module

public import CommutingLifts.LieVerticesOrbitBasis
public import CommutingLifts.LieVerticesNorms
public import CommutingLifts.LieVerticesProjectiveEmbed
public import Mathlib.GroupTheory.Sylow

/-!
# Sylow divisibility for actual projective submodules

A projective submodule of a finite group algebra is split. Apply
the orbit-column lemma to the underlying permutation basis indexed
by the group. For any p-subgroup P the chosen columns form whole
P-orbits of size |P|. This gives divisibility over arbitrary fields
of characteristic p, without assuming the field splits the group.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra

variable {G K : Type} [Group G] [Fintype G] [Field K]

private theorem stable_count (P : Subgroup G) (c : G → Bool)
    (hc : ∀ (g : P) i, c (g • i) = c i) :
    Nat.card P ∣ Fintype.card {i // c i} := by
  let f := fun i : G => if c i then (1 : ℕ) else 0
  have he : Fintype.card {i // c i} = ∑ g, f g := by
    rw [Fintype.card_subtype]
    simp only [f, sum_boole, Nat.cast_id]
  rw [he, ← Equiv.sum_comp (Equiv.inv G) f, ← Equiv.sum_comp (Norms.decompose P),
    Fintype.sum_prod_type, Nat.card_eq_fintype_card]
  apply Finset.dvd_sum
  intro q _
  have hm (g : P) : f ((LieVertices.rep q * g.val)⁻¹) = f (LieVertices.rep q)⁻¹ := by
    rw [mul_inv_rev]
    exact congrArg (fun a : Bool => if a then (1 : ℕ) else 0) (hc g⁻¹ _)
  change Fintype.card P ∣ ∑ g : P, f ((LieVertices.rep q * g.val)⁻¹)
  simp only [hm,sum_const,card_univ,smul_eq_mul]
  exact dvd_mul_right _ _

private theorem regular_atom (g : G) :
    (basis G K).equivFun (of K G g) = Pi.single g 1 := by
  apply (basis G K).equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_single, basis_apply, of_apply]

private theorem regular_move (P : Subgroup G) (g : P) (x : MonoidAlgebra K G) :
    (basis G K).equivFun (of K G g.val * x) =
      Packet.travel K P G g ((basis G K).equivFun x) := by
  induction x using MonoidAlgebra.induction_on with
  | of h =>
    rw [← map_mul,regular_atom,regular_atom,Packet.permute_atom]
    rfl
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,map_add]
  | smul r x hx => rw [Algebra.mul_smul_comm,map_smul,hx,map_smul,map_smul]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem subgroup_divides (P : Subgroup G) (hp : IsPGroup p P)
    (J : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G))
    (hJ : Module.Projective (MonoidAlgebra K G) J) :
    Nat.card P ∣ finrank K J := by
  obtain ⟨r,hr⟩ := Actual.projective_split (K := K) J.subtype J.subtype_injective hJ
  let e := (basis G K).equivFun
  let q := (r.restrictScalars K).comp e.symm.toLinearMap
  let s := e.toLinearMap.comp (J.subtype.restrictScalars K)
  have hs (v : J) : q (s v) = v := by
    change r (e.symm (e (J.subtype v))) = v
    rw [LinearEquiv.symm_apply_apply,hr]
  have he (g : P) (x : G → K) :
      s (q (Packet.travel K P G g x)) = Packet.travel K P G g (s (q x)) := by
    obtain ⟨y,rfl⟩ := e.surjective x
    change e (J.subtype (r (e.symm (Packet.travel K P G g (e y))))) =
      Packet.travel K P G g (e (J.subtype (r (e.symm (e y)))))
    rw [← regular_move,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    rw [← regular_move]
    exact congrArg e (by rw [← smul_eq_mul,map_smul,map_smul,smul_eq_mul])
  obtain ⟨c,hc,b,_⟩ := Packet.columns hp q s hs he
  rw [finrank_eq_card_basis b]
  exact stable_count P c hc

theorem sylow_divides (p : ℕ) [Fact p.Prime] [CharP K p]
    (J : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G))
    (hJ : Module.Projective (MonoidAlgebra K G) J) :
    p ^ (Nat.card G).factorization p ∣ finrank K J := by
  let P := Classical.arbitrary (Sylow p G)
  rw [← P.card_eq_multiplicity]
  exact subgroup_divides P P.isPGroup J hJ

end
end CommutingLifts.LieVertices.Small
