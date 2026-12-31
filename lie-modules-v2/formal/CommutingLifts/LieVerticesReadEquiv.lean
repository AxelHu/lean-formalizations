module
public import CommutingLifts.LieVerticesEdgeCocycle

/-!
# Equivariant determinant functionals and the sign character of the alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}
namespace Path

open Matrix

variable [LinearOrder X] [Fintype X] [Nonempty X]

variable {x : Full (Setoid X)} {s t u v : Setoid X}

open FlagAction Symmetry

variable (K : Type) [Field K]

open Equiv MulAction

abbrev Rho (X K : Type) [LinearOrder X] [Fintype X] [Field K] :
    Representation K (Perm X) (Coh X K) :=
  outer (G := Perm X) (d := mat (Setoid X) K) (matrix (G := Perm X) K) (square K _ _)

def twist (g : Perm X) : K := ((g.sign : ℤ) : K)

omit [Nonempty X] in
theorem twist_sq (g : Perm X) : twist K g * twist K g = 1 := by
  unfold twist
  conv_lhs => rhs; rw [← Perm.sign_inv g]
  rw [← Int.cast_mul,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,Int.cast_one]

omit [LinearOrder X] [Fintype X] [Nonempty X] in
theorem labelled (g : Perm X) (s : Setoid X) (hs : s ∈ x.val) :
    Setoid.comap (⇑g⁻¹) s ∈ (g • x).val :=
  mem_map.mpr ⟨s,hs,rfl⟩

omit [LinearOrder X] [Fintype X] [Nonempty X] in
theorem cardinal (g : Perm X) (x : Full (Setoid X)) : (g • x).val.card = x.val.card :=
  card_map _

theorem transport (g : Perm X) (e f : X → X) (h : ∀ i, e (g i) = g (f i))
    (x : Full (Setoid X)) : weight K e (g • x) = twist K g * weight K f x := by
  rw [weight,weight,cardinal]
  by_cases hx : x.val.card = Fintype.card X
  · rw [ite_eq_left hx,ite_eq_left hx]
    have he : table K e (g • x) = (table K f x).submatrix id (⇑g⁻¹) := by
      ext i j
      obtain ⟨s,hs,rfl⟩ := covers hx i
      obtain ⟨b,rfl⟩ := g.surjective j
      have hr := reads K e (labelled g s hs)
      rw [relabel_height] at hr
      rw [hr,submatrix_apply,id_eq,reads K f hs,show ∀ j, g⁻¹ (g j) = j from g.symm_apply_apply]
      change (if s (g⁻¹ (e (g b))) (g⁻¹ (g b)) then (1 : K) else 0) = _
      rw [h,show ∀ j, g⁻¹ (g j) = j from g.symm_apply_apply,show ∀ j, g⁻¹ (g j) = j from g.symm_apply_apply]
      rfl
    rw [he,det_permute',Perm.sign_inv]
    rfl
  · rw [ite_eq_right hx,ite_eq_right hx,mul_zero]

omit [LinearOrder X] [Nonempty X] in
theorem apply_perm (σ : Perm (Full (Setoid X))) (f : Full (Setoid X) → K)
    (x : Full (Setoid X)) : lin (perm K σ) f (σ x) = f x := by
  simp [lin,toLinAlgEquiv'_apply,mulVec,dotProduct,perm,ite_mul]

theorem equivariant (g : Perm X) (e f : X → X) (h : ∀ i, e (g i) = g (f i))
    (v : Coh X K) : evaluate K e (Rho X K g v) = twist K g * evaluate K f v := by
  obtain ⟨y,rfl⟩ := (boundaries (diff X K)).mkQ_surjective v
  let d := mat (Setoid X) K
  let σ := toPerm g (β := Full (Setoid X))
  let t : cycles d := cyclePerm σ (matrix K g)
  have eq : Rho X K g ((boundaries _).mkQ y) =
      (boundaries _).mkQ ⟨lin t.val y.val,preserves t y⟩ :=
    read_mk (square K _ _) (LinearEquiv.refl _ _) _ _
  rw [eq,eval_class,eval_class,mul_sum]
  symm
  apply Fintype.sum_equiv σ
  intro i
  change _ = lin (perm K σ) y.val (σ i) * weight K e (g • i)
  rw [apply_perm,transport K g e f h,mul_left_comm]

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
