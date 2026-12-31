import DotLie39.SmithFaithfulSixFactors

namespace DotLie39.SmithFaithfulSix
open scoped Classical
noncomputable section

def sixDiagonal {I:Type} (a:I→ℕ) : (I→ℤ)→ₗ[ℤ](I→ℤ) where
  toFun x i := (a i:ℤ)*x i
  map_add' x y := by ext i; simp only [Pi.add_apply,mul_add]
  map_smul' c x := by ext i; simp only [Pi.smul_apply,zsmul_eq_mul,RingHom.id_apply]; ring

def pairLinear {I:Type} [DecidableEq I] (u v:I) (a b c d:ℤ) :
    (I→ℤ)→ₗ[ℤ](I→ℤ) where
  toFun x i := if i=u then a*x u+b*x v else if i=v then c*x u+d*x v else x i
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' s x := by
    ext i
    simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,RingHom.id_apply]
    split_ifs <;> ring

theorem pairLinear_first {I:Type} [DecidableEq I] (u v:I) (a b c d:ℤ) (x:I→ℤ) :
    pairLinear u v a b c d x u = a*x u+b*x v := by simp [pairLinear]

theorem pairLinear_second {I:Type} [DecidableEq I] (u v:I) (h:u≠v) (a b c d:ℤ) (x:I→ℤ) :
    pairLinear u v a b c d x v = c*x u+d*x v := by simp [pairLinear,h.symm]

theorem pairLinear_other {I:Type} [DecidableEq I] (u v i:I) (hu:i≠u) (hv:i≠v)
    (a b c d:ℤ) (x:I→ℤ) : pairLinear u v a b c d x i=x i := by simp [pairLinear,hu,hv]

/-- The exact pair of coordinate changes, identity off two specified sites. -/
def pairLeft {I:Type} [DecidableEq I] (u v:I) (h:u≠v) : (I→ℤ)≃ₗ[ℤ](I→ℤ) where
  toLinearMap := pairLinear u v (-1) 1 (-3) 2
  invFun := pairLinear u v 2 (-1) 3 (-1)
  left_inv x := by
    funext i
    change pairLinear u v _ _ _ _ (pairLinear u v _ _ _ _ x) i = x i
    by_cases hu:i=u
    · subst i; simp only [pairLinear_first,pairLinear_second _ _ h]; ring
    by_cases hv:i=v
    · subst i; simp only [pairLinear_first,pairLinear_second _ _ h]; ring
    simp only [pairLinear_other _ _ _ hu hv]
  right_inv x := by
    funext i
    change pairLinear u v _ _ _ _ (pairLinear u v _ _ _ _ x) i = x i
    by_cases hu:i=u
    · subst i; simp only [pairLinear_first,pairLinear_second _ _ h]; ring
    by_cases hv:i=v
    · subst i; simp only [pairLinear_first,pairLinear_second _ _ h]; ring
    simp only [pairLinear_other _ _ _ hu hv]

def pairRight {I:Type} [DecidableEq I] (u v:I) (h:u≠v) : (I→ℤ)≃ₗ[ℤ](I→ℤ) where
  toLinearMap := pairLinear u v (-2) 3 (-1) 1
  invFun := pairLinear u v 1 (-3) 1 (-2)
  left_inv x := by
    funext i
    change pairLinear u v _ _ _ _ (pairLinear u v _ _ _ _ x) i = x i
    by_cases hu:i=u
    · subst i; simp only [pairLinear_first,pairLinear_second _ _ h]; ring
    by_cases hv:i=v
    · subst i; simp only [pairLinear_first,pairLinear_second _ _ h]; ring
    simp only [pairLinear_other _ _ _ hu hv]
  right_inv x := by
    funext i
    change pairLinear u v _ _ _ _ (pairLinear u v _ _ _ _ x) i = x i
    by_cases hu:i=u
    · subst i; simp only [pairLinear_first,pairLinear_second _ _ h]; ring
    by_cases hv:i=v
    · subst i; simp only [pairLinear_first,pairLinear_second _ _ h]; ring
    simp only [pairLinear_other _ _ _ hu hv]

def pairReplace {I:Type} [DecidableEq I] (a:I→ℕ) (u v:I) : I→ℕ :=
  fun i=>if i=u then 1 else if i=v then 6 else a i

/-- D_(2,3) is strictly equivalent over ℤ to D_(1,6), with each
other coordinate unchanged. Both changes have explicit integral inverses. -/
theorem pair_replace_equation {I:Type} [DecidableEq I] (a:I→ℕ) (u v:I) (h:u≠v)
    (hu:a u=2) (hv:a v=3) (x:I→ℤ) :
    pairLeft u v h (sixDiagonal a x) =
      sixDiagonal (pairReplace a u v) (pairRight u v h x) := by
  funext i
  change pairLinear u v (-1) 1 (-3) 2 (sixDiagonal a x) i =
    (pairReplace a u v i:ℤ)*pairLinear u v (-2) 3 (-1) 1 x i
  by_cases H:i=u
  · subst i; simp [pairLinear_first,sixDiagonal,pairReplace,hu,hv]
  by_cases H':i=v
  · subst i; simp [pairLinear_second _ _ h,sixDiagonal,pairReplace,hu,hv,h.symm]; ring
  simp [pairLinear_other _ _ _ H H',sixDiagonal,pairReplace,H,H']

end
end DotLie39.SmithFaithfulSix
