module

public import CommutingLifts.LieVerticesSmithLocalMap

/-!
# Clearing denominators in a Dynkin image

Clear the preimage under multiplication, not only the ambient
coordinates. The resulting integral vector belongs to the genuine
Dynkin lattice, without any extra saturation hypothesis.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Dynkin MonoidAlgebra Norms

variable (p : ℕ) [hp : Fact p.Prime] {G : Type} [Group G]

theorem clear_scalar (r : Zp p) :
    ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∃ b : ℤ, (d : Zp p) * r = b := by
  obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj (primeIdeal p).primeCompl r
  refine ⟨d.val,mt Ideal.mem_span_singleton.mpr ((Ideal.mem_primeCompl_iff (P := primeIdeal p)).mp d.property),b,?_⟩
  change r * algebraMap ℤ (Zp p) d.val = algebraMap ℤ (Zp p) b at hd
  rw [mul_comm,← map_intCast (algebraMap ℤ (Zp p)),
    ← map_intCast (algebraMap ℤ (Zp p)) b,Int.cast_id,Int.cast_id]
  exact hd

theorem clear_coefficients (x : A (Zp p) G) :
    ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∃ y : A ℤ G, localMap p G y = (d : Zp p) • x := by
  have hp' := Nat.prime_iff_prime_int.mp hp.out
  induction x using MonoidAlgebra.induction_on with
  | of g => exact ⟨1,hp'.not_dvd_one,of ℤ G g,by rw [Int.cast_one,one_smul,localMap_of]⟩
  | add x y hx hy =>
    obtain ⟨d,hd,a,ha⟩ := hx
    obtain ⟨e,he,b,hb⟩ := hy
    refine ⟨d*e,hp'.not_dvd_mul hd he,e • a + d • b,?_⟩
    rw [map_add,map_zsmul,map_zsmul,ha,hb,← Int.cast_smul_eq_zsmul (Zp p) d,
      ← Int.cast_smul_eq_zsmul (Zp p) e,Int.cast_mul,smul_add,smul_smul,smul_smul,
      mul_comm (e : Zp p) d]
  | smul r x hx =>
    obtain ⟨d,hd,a,ha⟩ := hx
    obtain ⟨e,he,b,hb⟩ := clear_scalar p r
    refine ⟨d*e,hp'.not_dvd_mul hd he,b • a,?_⟩
    rw [map_zsmul,ha,← Int.cast_smul_eq_zsmul (Zp p) b,← hb,Int.cast_mul,
      mul_smul,mul_smul,smul_comm r (d : Zp p),smul_comm (e : Zp p) (d : Zp p)]

theorem clear_lie {n : ℕ} (x : ideal (element (Zp p) n)) :
    ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∃ y : integralLie n, localLie p n y = (d : Zp p) • x := by
  obtain ⟨v,hv⟩ := x.property
  obtain ⟨d,hd,w,hw⟩ := clear_coefficients p v
  refine ⟨d,hd,⟨right (element ℤ n) w,w,rfl⟩,?_⟩
  apply Subtype.ext
  change localMap p _ (w * element ℤ n) = (d : Zp p) • x.val
  rw [map_mul,hw,localMap_element,← hv,smul_mul_assoc]
  rfl

end
end CommutingLifts.LieVertices.Smith
