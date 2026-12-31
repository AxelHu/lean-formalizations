module
public import CommutingLifts.LieVerticesYoungFreeGrading
public import CommutingLifts.LieVerticesSmithAction
public import CommutingLifts.LieVerticesWordOmega

/-!
# The same Dynkin word and the same sign convention over arbitrary commutative rings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Dynkin Word Smith MonoidAlgebra
namespace Multilinear

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

def expand (R : Type) [CommRing R] (n : ℕ) : Smith.A R (Sn n) →ₗ[R] W R (Letter n) :=
  mapDomainLinearMap R R fun g : Sn n => FreeMonoid.ofList ((standard n).map g)

theorem single (g : Sn n) (r : R) :
    expand R n (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (FreeMonoid.ofList ((standard n).map g)) r :=
  mapDomain_single

theorem atom (g : Sn n) :
    expand R n (of R _ g) = letterWord R ((standard n).map g) := by
  rw [of_apply,single,letterWord,of_apply]

theorem faithful (R : Type) [CommRing R] (n : ℕ) : Function.Injective (expand R n) := by
  apply mapDomain_injective
  intro g h he
  have he' : (standard n).map g = (standard n).map h :=
    congrArg FreeMonoid.toList he
  exact Equiv.ext fun i => List.map_inj_left.mp he' i (complete _)

theorem rename (g : Sn n) (y : Smith.A R (Sn n)) :
    expand R n (of R _ g * y) = Word.subst g (expand R n y) := by
  induction y using MonoidAlgebra.induction_on with
  | of h =>
    rw [← map_mul (of R _) g h,atom,atom,subst_word,List.map_map]
    rfl
  | add a b ha hb => rw [mul_add,map_add,map_add,map_add,ha,hb]
  | smul r a ha => rw [Algebra.mul_smul_comm,map_smul,map_smul,map_smul,ha]

variable (φ : R →+* S)
theorem expand_map (x : Smith.A R (Sn n)) :
    mapRingHom _ φ (expand R n x) = expand S n (mapRingHom _ φ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single g r => rw [single,mapRingHom_single,mapRingHom_single,single]

theorem element_map (n : ℕ) :
    mapRingHom _ φ (element R n) = element S n := by
  unfold element
  generalize n-1 = d
  induction d with
  | zero => rw [initialProduct,map_one,initialProduct]
  | succ d ih =>
    rw [initialProduct,map_mul,ih,map_sub,map_one,initialProduct,
      of_apply,of_apply,mapRingHom_single,map_one]

theorem comb_map {D : Type} (v : List D) : mapRingHom _ φ (comb R v) = comb S v := by
  induction v using List.reverseRecOn with
  | nil => rw [comb,comb,map_zero]
  | append_singleton v a ih =>
    by_cases hv : v = []
    · subst v
      change mapRingHom _ φ (letterWord R [a]) = letterWord S [a]
      rw [letterWord,letterWord,of_apply,of_apply,mapRingHom_single,map_one]
    rw [comb_concat hv,comb_concat hv]
    simp only [bracket,map_sub,map_mul,ih,letterWord,of_apply,mapRingHom_single,map_one]

theorem integral (hn : 1 ≤ n) : expand ℤ n (element ℤ n) = comb ℤ (standard n) := by
  have h : mapRingHom _ (Int.castRingHom ℚ) (expand ℤ n (element ℤ n)) =
      mapRingHom _ (Int.castRingHom ℚ) (comb ℤ (standard n)) := by
    rw [expand_map,element_map,comb_map,element,agrees]
    exact Word.omega hn
  ext v
  have he := congrArg (fun x : W ℚ (Letter n) => x.coeff v) h
  simp only [coeff_mapRingHom,Int.coe_castRingHom] at he
  exact Int.cast_injective (α := ℚ) he

theorem expansion (R : Type) [CommRing R] (hn : 1 ≤ n) :
    expand R n (element R n) = comb R (standard n) := by
  have h := congrArg (mapRingHom _ (Int.castRingHom R)) (integral hn)
  rwa [expand_map,element_map,comb_map] at h

end Multilinear

end LieVertices

end
end CommutingLifts
