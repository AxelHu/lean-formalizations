module
public import CommutingLifts.LieProportionsAssembly
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Concatenating elements of the position algebras on disjoint intervals
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open MonoidAlgebra

variable {K L A : Type} [Field K] [Field L] {m n : ℕ}

def block (m n : ℕ) : (Perms m × Perms n) →* Perms (m+n) :=
  (Equiv.permCongrHom finSumFinEquiv).toMonoidHom.comp (Equiv.Perm.sumCongrHom _ _)

theorem block_append (u : Fin m → A) (v : Fin n → A) (g : Perms m) (h : Perms n) :
    Fin.append u v ∘ block m n (g,h) = Fin.append (u ∘ g) (v ∘ h) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    change Fin.append u v (finSumFinEquiv ((Equiv.sumCongr g h)
      (finSumFinEquiv.symm (Fin.castAdd n i)))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    change Fin.append u v (Fin.castAdd n (g i)) = _
    rw [Fin.append_left, Fin.append_left]
    rfl
  | right i =>
    change Fin.append u v (finSumFinEquiv ((Equiv.sumCongr g h)
      (finSumFinEquiv.symm (Fin.natAdd m i)))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    change Fin.append u v (Fin.natAdd m (h i)) = _
    rw [Fin.append_right, Fin.append_right]
    rfl

def left (K : Type) [Field K] (m n : ℕ) : Regular K m →ₐ[K] Regular K (m+n) :=
  mapDomainAlgHom K K ((block m n).comp (MonoidHom.inl _ _))

def right (K : Type) [Field K] (m n : ℕ) : Regular K n →ₐ[K] Regular K (m+n) :=
  mapDomainAlgHom K K ((block m n).comp (MonoidHom.inr _ _))

def splice (a : Regular K m) (b : Regular K n) : Regular K (m+n) :=
  left K m n a * right K m n b

theorem left_of (n : ℕ) (g : Perms m) :
    left K m n (of K _ g) = of K _ (block m n (g,1)) := by
  rw [left, mapDomainAlgHom_apply, of_apply, mapDomain_single]
  rfl

theorem right_of (m : ℕ) (h : Perms n) :
    right K m n (of K _ h) = of K _ (block m n (1,h)) := by
  rw [right, mapDomainAlgHom_apply, of_apply, mapDomain_single]
  rfl

theorem commute (a : Regular K m) (b : Regular K n) :
    right K m n b * left K m n a = left K m n a * right K m n b := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      rw [left_of, right_of, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      simp [Prod.mk_mul_mk]
    | add x y hx hy => rw [map_add,add_mul,mul_add,hx,hy]
    | smul r x hx => rw [map_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,hx]
  | add x y hx hy => rw [map_add,mul_add,add_mul,hx,hy]
  | smul r x hx => rw [map_smul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,hx]

theorem splice_mul (a a' : Regular K m) (b b' : Regular K n) :
    splice a b * splice a' b' = splice (a*a') (b*b') := by
  unfold splice
  rw [mul_assoc, ← mul_assoc (right K m n b), commute, map_mul, map_mul]
  simp only [mul_assoc]

theorem splice_of (g : Perms m) (h : Perms n) :
    splice (of K _ g) (of K _ h) = of K _ (block m n (g,h)) := by
  rw [splice,left_of,right_of,← map_mul,← map_mul]
  simp [Prod.mk_mul_mk]

theorem splice_linear {P : Regular K m → Regular K n → Prop}
    (base : ∀ (g : Perms m) (h : Perms n), P (of K _ g) (of K _ h))
    (addL : ∀ a a' b, P a b → P a' b → P (a+a') b)
    (addR : ∀ a b b', P a b → P a b' → P a (b+b'))
    (smulL : ∀ (r : K) a b, P a b → P (r • a) b)
    (smulR : ∀ (r : K) a b, P a b → P a (r • b))
    (a : Regular K m) (b : Regular K n) : P a b := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    exact MonoidAlgebra.induction_on b (base g) (addR _) (fun r x => smulR r _ x)
  | add x y hx hy => exact addL _ _ _ hx hy
  | smul r x hx => exact smulL r _ _ hx

def flipIso (m n : ℕ) : Fin (n+m) ≃ Fin (m+n) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)

def flipBlock (m n : ℕ) : Perms (m+n) :=
  (Equiv.cast (congrArg Fin (Nat.add_comm m n))).trans (flipIso m n)

theorem flip_parts (u : Fin m → A) (v : Fin n → A) :
    Fin.append u v ∘ flipIso m n = Fin.append v u := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    change Fin.append u v (finSumFinEquiv ((Equiv.sumComm (Fin n) (Fin m))
      (finSumFinEquiv.symm (Fin.castAdd m i)))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact (Fin.append_right u v i).trans (Fin.append_left v u i).symm
  | right i =>
    change Fin.append u v (finSumFinEquiv ((Equiv.sumComm (Fin n) (Fin m))
      (finSumFinEquiv.symm (Fin.natAdd n i)))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact (Fin.append_left u v i).trans (Fin.append_right v u i).symm

theorem list_cast (h : m = n) (v : Fin n → A) :
    List.ofFn (v ∘ (Equiv.cast (congrArg Fin h))) = List.ofFn v := by
  subst n
  rfl

theorem flip_list (u : Fin m → A) (v : Fin n → A) :
    List.ofFn (Fin.append u v ∘ flipBlock m n) = List.ofFn v ++ List.ofFn u := by
  change List.ofFn ((Fin.append u v ∘ flipIso m n) ∘ Equiv.cast (congrArg Fin (Nat.add_comm m n))) = _
  rw [list_cast (Nat.add_comm m n), flip_parts, List.ofFn_fin_append]

def alt (a : Regular K m) (b : Regular K n) : Regular K (m+n) :=
  splice a b * (1 - of K _ (flipBlock m n))

theorem splice_alt {a a' : Regular K m} {b b' : Regular K n}
    (ha : a*a' = a') (hb : b*b' = b') : splice a b * alt a' b' = alt a' b' := by
  rw [alt,← mul_assoc,splice_mul,ha,hb]

theorem map_basis (φ : K →+* L) (g : Perms n) :
    mapRingHom _ φ (of K _ g) = of L _ g := by
  rw [of_apply,mapRingHom_single,map_one,of_apply]

theorem coeff_smul_map (φ : K →+* L) (r : K) (a : Regular K n) :
    mapRingHom _ φ (r • a) = φ r • mapRingHom _ φ a := by
  apply coeff_injective
  apply Finsupp.ext
  intro g
  rw [coeff_mapRingHom,coeff_smul,coeff_smul,_root_.smul_apply,_root_.smul_apply,
    coeff_mapRingHom,smul_eq_mul,smul_eq_mul,map_mul]

theorem map_splice (φ : K →+* L) (a : Regular K m) (b : Regular K n) :
    mapRingHom _ φ (splice a b) = splice (mapRingHom _ φ a) (mapRingHom _ φ b) := by
  induction a, b using splice_linear with
  | base g h => rw [splice_of,map_basis,map_basis,map_basis,splice_of]
  | addL a a' b h h' =>
    simp only [splice,map_add,add_mul] at *
    rw [h,h']
  | addR a b b' h h' =>
    simp only [splice,map_add,mul_add] at *
    rw [h,h']
  | smulL r a b h =>
    simp only [splice,coeff_smul_map,map_smul,Algebra.smul_mul_assoc] at *
    rw [h]
  | smulR r a b h =>
    simp only [splice,coeff_smul_map,map_smul,Algebra.mul_smul_comm] at *
    rw [h]

theorem map_alt (φ : K →+* L) (a : Regular K m) (b : Regular K n) :
    mapRingHom _ φ (alt a b) = alt (mapRingHom _ φ a) (mapRingHom _ φ b) := by
  rw [alt,alt,map_mul,map_sub,map_one,map_basis,map_splice]

end Place

end LieProportions

end
end CommutingLifts
