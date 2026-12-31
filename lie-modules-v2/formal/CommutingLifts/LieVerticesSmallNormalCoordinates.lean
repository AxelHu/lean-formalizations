module

public import CommutingLifts.LieVerticesSmallOrbits
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Coordinates for the normalizer of a free elementary abelian action

A normalizing permutation is determined by its conjugation action
on P, the images of the chosen origins and the induced permutation
of the orbit set. Conversely, all these choices are possible.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Equiv

namespace FreeAction

variable {n p : ℕ} {P : Subgroup (Sn n)} (h : Supported P (Letter n) p)

local notation "T" => Index P (Letter n)

def affine (u : MulAut P) (f : T → P) (t : Perm T) : Sn n :=
  (chart h).permCongr
    { toFun := fun x => (u x.1 * f x.2,t x.2)
      invFun := fun y => (u.symm (y.1 * (f (t.symm y.2))⁻¹),t.symm y.2)
      left_inv := by rintro ⟨g,i⟩; simp
      right_inv := by rintro ⟨g,i⟩; simp }

theorem affine_apply (u : MulAut P) (f : T → P) (t : Perm T) (g : P) (i : T) :
    affine h u f t (chart h (g,i)) = chart h (u g * f i,t i) := by
  rw [affine,permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem affine_conj (u : MulAut P) (f : T → P) (t : Perm T) (g : P) :
    affine h u f t * g.val * (affine h u f t)⁻¹ = (u g).val := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Equiv.ext
  intro x
  obtain ⟨⟨k,i⟩,rfl⟩ := (chart h).surjective x
  rw [Perm.mul_apply,Perm.mul_apply,← chart_mul h,affine_apply,affine_apply,map_mul,
    mul_assoc,chart_mul h]

theorem normalizes (u : MulAut P) (f : T → P) (t : Perm T) :
    affine h u f t ∈ NormGroup P := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · intro hx
    exact (affine_conj h u f t ⟨x,hx⟩).symm ▸ (u ⟨x,hx⟩).property
  · intro hx
    obtain ⟨g,hg⟩ := u.surjective ⟨_,hx⟩
    have he := affine_conj h u f t g
    rw [hg] at he
    have eq : g.val = x := mul_left_cancel (mul_right_cancel he)
    exact eq ▸ g.property

def assemble (a : MulAut P × (T → P) × Perm T) : NormGroup P :=
  ⟨affine h a.1 a.2.1 a.2.2,normalizes h _ _ _⟩

theorem assemble_injective : Function.Injective (assemble h) := by
  rintro ⟨u,f,t⟩ ⟨v,k,s⟩ he
  have h₀ : affine h u f t = affine h v k s := congrArg Subtype.val he
  have h₁ : u = v := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    rw [← affine_conj h u f t,← affine_conj h v k s,h₀]
  have h₂ (i : T) : (f i,t i) = (k i,s i) := by
    apply (chart h).injective
    simpa only [affine_apply,map_one,one_mul] using DFunLike.congr_fun h₀ (chart h (1,i))
  exact Prod.ext h₁ (Prod.ext (funext fun i => congrArg Prod.fst (h₂ i))
    (Equiv.ext fun i => congrArg Prod.snd (h₂ i)))

theorem assemble_surjective : Function.Surjective (assemble h) := by
  intro x
  let u := P.normalizerMonoidHom x
  let b (i : T) := (chart h).symm (x.val (chart h (1,i)))
  have hb (g : P) (i : T) :
      x.val (chart h (g,i)) = chart h (u g * (b i).1,(b i).2) := by
    have he : x.val * g.val = (u g).val * x.val :=
      mul_inv_eq_iff_eq_mul.mp (show x.val * g.val * x.val⁻¹ = (u g).val from rfl)
    conv_lhs =>
      rhs
      rw [← mul_one g,chart_mul h]
    rw [← Perm.mul_apply,he,Perm.mul_apply,chart_mul h,Prod.mk.eta]
    unfold b
    rw [Equiv.apply_symm_apply]
  have hi : Function.Injective (fun i => (b i).2) := by
    intro i j hij
    change (b i).2 = (b j).2 at hij
    let g := u.symm ((b i).1 * (b j).1⁻¹)
    have he : x.val (chart h (1,i)) = x.val (chart h (g,j)) := by
      unfold g
      rw [hb,hb,map_one,one_mul,u.apply_symm_apply,inv_mul_cancel_right,hij]
    exact congrArg Prod.snd ((chart h).injective (x.val.injective he))
  let t : Perm T := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  refine ⟨(u,fun i => (b i).1,t),?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨⟨g,i⟩,rfl⟩ := (chart h).surjective y
  exact (affine_apply h _ _ _ _ _).trans (hb g i).symm

end FreeAction

end
end CommutingLifts.LieVertices.Small
