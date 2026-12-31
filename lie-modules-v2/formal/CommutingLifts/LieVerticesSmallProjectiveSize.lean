module

public import CommutingLifts.LieVerticesOrbitBasis
public import CommutingLifts.LieVerticesNorms
public import CommutingLifts.LieVerticesTraceTest
public import Mathlib.GroupTheory.Sylow

/-!
# Projective dimension bounds outside the regular module

Use the trace criterion to split an arbitrary finite-dimensional
projective module inside a permutation module on pairs (g,i).
The group acts on the first factor alone. A selection of whole
subgroup orbits therefore proves the required divisibility.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Module

namespace Bounds

variable {K G M : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [FiniteDimensional K M] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem projective_size {P : Subgroup G} (hp : IsPGroup p P)
    (h : Projective (MonoidAlgebra K G) M) : Nat.card P ∣ finrank K M := by
  obtain ⟨u,hu⟩ := projective_trace (K := K) h
  let I := Fin (finrank K M)
  let e : M ≃ₗ[K] (I → K) := (finBasis K M).equivFun
  let : MulAction P (G × I) :=
    { smul := fun g x => (g.val * x.1,x.2)
      one_smul := by rintro ⟨x,i⟩; exact Prod.ext (one_mul x) rfl
      mul_smul := fun g k x => Prod.ext (mul_assoc g.val k.val x.1) rfl }
  let a := act K G M
  let row (g : G) : (G × I → K) →ₗ[K] (I → K) :=
    LinearMap.pi fun i => LinearMap.proj (g,i)
  let q : (G × I → K) →ₗ[K] M :=
    ∑ g : G, (a g).comp (e.symm.toLinearMap.comp (row g))
  let s : M →ₗ[K] (G × I → K) :=
    LinearMap.pi fun x => (LinearMap.proj x.2).comp
      (e.toLinearMap.comp (u.comp (a x.1⁻¹)))
  have split (v : M) : q (s v) = v := by
    have hh := LinearMap.congr_fun hu v
    rw [LinearMap.sum_apply] at hh
    unfold q
    rw [LinearMap.sum_apply]
    refine Eq.trans (sum_congr rfl fun g _ => ?_) hh
    change a g (e.symm (e (u (a g⁻¹ v)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have move (g : P) (x : G × I → K) :
      q (Packet.travel K P (G × I) g x) = a g.val (q x) := by
    unfold q
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum,← Equiv.sum_comp (Equiv.mulLeft g.val)]
    apply sum_congr rfl
    intro k _
    have he : row (g.val*k) (Packet.travel K P (G × I) g x) = row k x := by
      funext i
      change x (g.val⁻¹ * (g.val*k),i) = x (k,i)
      rw [inv_mul_cancel_left]
    simp only [Equiv.coe_mulLeft,LinearMap.comp_apply,he,map_mul,mul_apply_eq_comp]
  have comm (g : P) (x : G × I → K) :
      s (q (Packet.travel K P (G × I) g x)) = Packet.travel K P (G × I) g (s (q x)) := by
    rw [move]
    funext y
    change e (u (a y.1⁻¹ (a g.val (q x)))) y.2 =
      e (u (a (g.val⁻¹ * y.1)⁻¹ (q x))) y.2
    rw [mul_inv_rev,inv_inv,map_mul,mul_apply_eq_comp]
  obtain ⟨c,hc,b,_⟩ := Packet.columns hp q s split comm
  have hc' : Fintype.card {x // c x} = ∑ y, if c y then (1 : ℕ) else 0 := by
    simp only [Fintype.card_subtype,sum_boole,Nat.cast_id]
  rw [finrank_eq_card_basis b,hc',Fintype.sum_prod_type_right]
  apply Finset.dvd_sum
  intro i _
  let f := fun g : G => if c (g,i) then (1 : ℕ) else 0
  change Nat.card P ∣ ∑ g, f g
  rw [← Equiv.sum_comp (Equiv.inv G) f,← Equiv.sum_comp (Norms.decompose P),
    Fintype.sum_prod_type,Nat.card_eq_fintype_card]
  apply Finset.dvd_sum
  intro t _
  have hs (g : P) : f ((LieVertices.rep t * g.val)⁻¹) = f (LieVertices.rep t)⁻¹ := by
    rw [mul_inv_rev]
    exact congrArg (fun z : Bool => if z then (1 : ℕ) else 0)
      (hc g⁻¹ ((LieVertices.rep t)⁻¹,i))
  change Fintype.card P ∣ ∑ g : P, f ((LieVertices.rep t * g.val)⁻¹)
  simp only [hs,sum_const,card_univ,smul_eq_mul]
  exact dvd_mul_right _ _

theorem ppower_divides {a : ℕ} (hdiv : p^a ∣ Nat.card G)
    (h : Projective (MonoidAlgebra K G) M) : p^a ∣ finrank K M := by
  let S := Classical.arbitrary (Sylow p G)
  have hs := projective_size (K := K) S.isPGroup h
  rw [S.card_eq_multiplicity] at hs
  have ha := ((Fact.out : p.Prime).pow_dvd_iff_le_factorization
    (Nat.card_pos (α := G)).ne').mp hdiv
  exact (pow_dvd_pow p ha).trans hs

end Bounds

end
end CommutingLifts.LieVertices.Small
