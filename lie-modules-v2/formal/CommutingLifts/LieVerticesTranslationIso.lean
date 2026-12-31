module
public import CommutingLifts.LieVerticesTranslationBlocks

/-!
# The full permutation normalizer with its semidirect multiplication law
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Actual Equiv
namespace Flags.Partition.Normal.Grid
variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ}

variable (s : Supported P X p) (B : Grid P X)

theorem back_at (v : Perm X) (x : X) : v⁻¹ (v x) = x :=
  v.symm_apply_apply x

theorem realize_mul (w z : Blocks P) :
    B.realizeBlock s (w*z) = B.realizeBlock s w * B.realizeBlock s z := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨⟨h,i⟩,rfl⟩ := B.e.surjective x
  rw [Subgroup.coe_mul,Perm.mul_apply,realize_at,realize_at,realize_at,
    SemidirectProduct.mul_left,SemidirectProduct.mul_right,Prod.fst_mul,Prod.snd_mul,
    Perm.mul_apply,Pi.mul_apply,turn_apply,back_at,map_mul,mul_assoc]
  rfl

theorem realize_injective : Function.Injective (B.realizeBlock s) := by
  rintro ⟨t,d⟩ ⟨u,e⟩ he
  have hd : d = e := Prod.ext
    (by simpa only [realize_linear] using congrArg P.normalizerMonoidHom he)
    (by simpa only [realize_slots] using congrArg (slots P X) he)
  subst e
  have ht : t = u := by
    funext j
    obtain ⟨i,rfl⟩ := d.2.surjective j
    have hx := congrArg (fun g : NormGroup P => B.coord (g.val (B.e (1,i)))) he
    simpa only [realize_at,point,map_one,mul_one] using hx
  rw [ht]

include s in
theorem recover_action (g : NormGroup P) (h : P) (i : Index P X) :
    g.val (B.e (h,i)) =
      B.e (B.coord (g.val (B.e (1,i))) * P.normalizerMonoidHom g h,slots P X g i) := by
  have hi : label P (g.val (B.e (1,i))) = slots P X g i := by
    change label P (g.val • B.e (1,i)) = _
    rw [← on_label,B.position]
  have hg := conjugation g h (B.e (1,i))
  rw [← B.step,mul_one] at hg
  change _ • (g.val (B.e (1,i))) = g.val (B.e (h,i)) at hg
  rw [← hg,s.1, B.step,← hi,B.recover]

def origins (g : NormGroup P) : Shifts P :=
  fun i => B.coord (g.val (B.e (1,(slots P X g)⁻¹ i)))

theorem realize_surjective : Function.Surjective (B.realizeBlock s) := by
  intro g
  refine ⟨⟨B.origins g,P.normalizerMonoidHom g,slots P X g⟩,?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨⟨h,i⟩,rfl⟩ := B.e.surjective x
  rw [realize_at]
  simp only [origins,back_at]
  exact (B.recover_action s g h i).symm

def normalizer : Blocks P ≃* NormGroup P where
  toEquiv := Equiv.ofBijective _ ⟨B.realize_injective s,B.realize_surjective s⟩
  map_mul' := B.realize_mul s

theorem normalizer_apply (w : Blocks P) : B.normalizer s w = B.realizeBlock s w := rfl

end Flags.Partition.Normal.Grid

end LieVertices

end
end CommutingLifts
