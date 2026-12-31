import MahlerCurves.Factor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.Field

/-! The primitive integral multiple of the rational minimal polynomial.
Divisibility is over the integers, not only over the rationals. -/

noncomputable section
namespace MahlerCurves
open Polynomial IsLocalization
open scoped Polynomial nonZeroDivisors

def primitive (a : ℝ) : ℤ[X] := (integerNormalization (ℤ⁰) (minpoly ℚ a)).primPart

def BoundedMahler (a b : ℝ) : Prop := IsAlgebraic ℚ a ∧ measure (primitive a) ≤ b

theorem eval_integer (p : ℤ[X]) (a : ℝ) :
    (realPoly p).eval a = aeval a (p.map (algebraMap ℤ ℚ)) := by
  rw [aeval_map_algebraMap,aeval_def,realPoly,eval_map]
  rfl

theorem dvd_integer {p q : ℤ[X]} (hp : p.IsPrimitive)
    (h : p.map (algebraMap ℤ ℚ) ∣ q.map (algebraMap ℤ ℚ)) : p ∣ q := by
  obtain ⟨g,hg⟩ := h
  have hl : g ∈ lifts (algebraMap ℤ ℚ) :=
    hp.map_mul_mem_lifts_iff.mp ⟨q,hg⟩
  obtain ⟨r,hr⟩ := hl
  refine ⟨r,map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective _ _) ?_⟩
  change r.map (algebraMap ℤ ℚ) = g at hr
  rw [Polynomial.map_mul,hg,hr]

theorem primitive_spec {a : ℝ} (ha : IsAlgebraic ℚ a) :
    Common a (primitive a) ∧ (realPoly (primitive a)).eval a = 0 := by
  let f := integerNormalization (ℤ⁰) (minpoly ℚ a)
  have hn : f ≠ 0 := by
    simpa [f,IsFractionRing.integerNormalization_eq_zero_iff] using minpoly.ne_zero ha.isIntegral
  have hpr : (primitive a).IsPrimitive := f.isPrimitive_primPart
  obtain ⟨b,hb,(hf : f.map (algebraMap ℤ ℚ) = _)⟩ :=
    integerNormalization_spec (ℤ⁰) (minpoly ℚ a)
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at hf
  have hu : IsUnit (C (algebraMap ℤ ℚ b)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap ℤ ℚ)
      (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb))).map C
  have hd : (primitive a).map (algebraMap ℤ ℚ) ∣ minpoly ℚ a := by
    have h : (primitive a).map (algebraMap ℤ ℚ) ∣ f.map (algebraMap ℤ ℚ) :=
      Polynomial.map_dvd _ f.primPart_dvd
    rw [hf] at h
    obtain ⟨r,hr⟩ := isUnit_iff_dvd_one.mp hu
    exact h.trans ⟨r,by rw [mul_right_comm,← hr,one_mul]⟩
  constructor
  · refine ⟨hpr.ne_zero,fun q hq => dvd_integer hpr (hd.trans ?_)⟩
    exact minpoly.dvd_iff.mpr ((eval_integer q a).symm.trans hq)
  · have he : (realPoly f).eval a = 0 := by
      rw [eval_integer,hf,map_mul,minpoly.aeval,mul_zero]
    rw [f.eq_C_content_mul_primPart,realPoly_mul,eval_mul] at he
    have hc : (realPoly (C f.content)).eval a ≠ 0 := by
      simpa [realPoly,content_eq_zero_iff] using hn
    exact (mul_eq_zero.mp he).resolve_left hc

theorem common_transcendental {a : ℝ} (ha : ¬ IsAlgebraic ℚ a) (P : ℤ[X]) (hP : P ≠ 0) :
    Common a P := by
  refine ⟨hP,fun q hq => ?_⟩
  have he : q = 0 := by
    by_contra hn
    have hm : q.map (algebraMap ℤ ℚ) ≠ 0 :=
      fun h => hn (map_injective _ (IsFractionRing.injective _ _) (h.trans (Polynomial.map_zero _).symm))
    exact ha ⟨_,hm,(eval_integer q a).symm.trans hq⟩
  rw [he]
  exact dvd_zero _

theorem exists_larger {a b : ℝ} (h : ¬BoundedMahler a b) :
    ∃ P, Common a P ∧ b < measure P := by
  by_cases ha : IsAlgebraic ℚ a
  · exact ⟨_,(primitive_spec ha).1,lt_of_not_ge (fun hh => h ⟨ha,hh⟩)⟩
  · obtain ⟨m,hm⟩ := exists_nat_gt (max b 0)
    obtain ⟨hb,hp⟩ := max_lt_iff.mp hm
    refine ⟨C (m:ℤ), common_transcendental ha _ (by simp; exact_mod_cast hp.ne'),?_⟩
    rw [measure,realPoly,Polynomial.map_C,Polynomial.map_C,mahlerMeasure_const]
    simpa using hb

end MahlerCurves
