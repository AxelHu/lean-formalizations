import DotLie39.SmithFaithfulSixRepresentation
import CommutingLifts.LieVerticesRightFormula

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Dynkin
open CycleCount
open scoped Classical
noncomputable section

theorem primitive_six_power_eq_iff {K:Type} [Field K] {ξ:K} (hξ:IsPrimitiveRoot ξ 6)
    (a b:ℕ) (ha:a<6) : ξ^a=ξ^b ↔ a=b%6 := by
  have H : ξ^b=ξ^(b%6) := by
    conv_lhs => rw [←Nat.mod_add_div b 6,pow_add,pow_mul,hξ.pow_eq_one,one_pow,mul_one]
  rw [H]
  have hb : b%6<6 := Nat.mod_lt _ (by decide)
  have hnon : ξ≠0 := by
    intro he
    have h := hξ.pow_eq_one
    rw [he] at h
    norm_num at h
  constructor
  · intro he
    rcases le_total a (b%6) with hab|hba
    · have hd : ξ^(b%6-a)=1 := by
        apply mul_left_cancel₀ (pow_ne_zero a hnon)
        rw [←pow_add,Nat.add_sub_of_le hab,mul_one,he]
      have Hdvd := (hξ.pow_eq_one_iff_dvd _).mp hd
      omega
    · have hd : ξ^(a-b%6)=1 := by
        apply mul_left_cancel₀ (pow_ne_zero (b%6) hnon)
        rw [←pow_add,Nat.add_sub_of_le hba,mul_one,he]
      have Hdvd := (hξ.pow_eq_one_iff_dvd _).mp hd
      omega
  · intro he
    rw [he]

theorem faithfulLines_actualGood {R K:Type} [CommRing R] [Field K] [Algebra R K]
    (z:Rˣ) (hz:z^6=1) (hξ:IsPrimitiveRoot (algebraMap R K (z:R)) 6)
    (o:Orbit 6 Normalized) :
    Admissible (RightAction.lines (faithfulLines z hz)) (algebraMap R K (z:R)) o ↔
      ActualGood o := by
  rw [RightAction.test]
  change algebraMap R K ((z^(normalizeExponent (o.out.val*longCycle^len o)).val : Rˣ):R) =
    (algebraMap R K (z:R))^len o ↔ ActualGood o
  rw [Units.val_pow_eq_pow_val,map_pow]
  exact primitive_six_power_eq_iff hξ _ _ (normalizeExponent _).isLt

theorem faithfulLines_good_card {R K:Type} [CommRing R] [Field K] [Algebra R K]
    (z:Rˣ) (hz:z^6=1) (hξ:IsPrimitiveRoot (algebraMap R K (z:R)) 6) :
    Nat.card {o:Orbit 6 Normalized//
      Admissible (RightAction.lines (faithfulLines z hz)) (algebraMap R K (z:R)) o} = 22 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (faithfulLines_actualGood z hz hξ))]
  exact actual_good_card

theorem faithfulLines_lost_two_card {R K:Type} [CommRing R] [Field K] [Algebra R K]
    (z:Rˣ) (hz:z^6=1) (hξ:IsPrimitiveRoot (algebraMap R K (z:R)) 6) :
    Nat.card {o:Orbit 6 Normalized//
      Admissible (RightAction.lines (faithfulLines z hz)) (algebraMap R K (z:R)) o ∧ 2∣mult o} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (fun o => and_congr (faithfulLines_actualGood z hz hξ o) Iff.rfl))]
  exact actual_lost_two_card

theorem faithfulLines_lost_three_card {R K:Type} [CommRing R] [Field K] [Algebra R K]
    (z:Rˣ) (hz:z^6=1) (hξ:IsPrimitiveRoot (algebraMap R K (z:R)) 6) :
    Nat.card {o:Orbit 6 Normalized//
      Admissible (RightAction.lines (faithfulLines z hz)) (algebraMap R K (z:R)) o ∧ 3∣mult o} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (fun o => and_congr (faithfulLines_actualGood z hz hξ o) Iff.rfl))]
  exact actual_lost_three_card


end
end DotLie39.SmithFaithfulSix
