module

public import CommutingLifts.LieVerticesTraceRankAmbient

/-!
# An inequality of two ordinary norm ranks implies local norm coverage
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Smith MonoidAlgebra

variable (K : Type) [Field K] {G : Type} [Group G] {n : ℕ} (P : Subgroup (Sn n))

theorem cast_left (g : G) (x : A ℤ G) :
    regular K G g (Smith.cast K G x) = Smith.cast K G (regular ℤ G g x) := by
  change of K G g * coeffMap K G x = coeffMap K G (of ℤ G g * x)
  rw [map_mul,of_apply,of_apply]
  simp only [coeffMap,mapRingHom_single,map_one]

theorem ambient_cast (x : A ℤ (Sn n)) :
    ambient K P (Smith.cast K _ x) = Smith.cast K _ (ambient ℤ P x) := by
  have he : element K n = omegaElement K n := agrees K _ _
  rw [ambient,ambient,LinearMap.comp_apply,LinearMap.comp_apply,
    he,cast_intertwines,norm_apply,norm_apply,map_sum]
  exact sum_congr rfl fun g _ => cast_left K g.val _

variable {p : ℕ} [Fact p.Prime]

theorem bound_of_comparison
    (h : finrank ℚ (LinearMap.range (sub (lieRep ℚ n) P).norm) ≤
      finrank (ZMod p) (LinearMap.range (sub (lieRep (ZMod p) n) P).norm)) :
    ∃ k : ℤ, ¬(p : ℤ) ∣ k ∧ Bound k (ambient ℤ P).range := by
  rw [← ambient_rank,← ambient_rank] at h
  exact bound_of_rank (MonoidAlgebra.basis (Sn n) ℤ) (group_extension ℚ _)
    (group_extension (ZMod p) _) (ambient_cast ℚ P) (ambient_cast (ZMod p) P) h

theorem norm_of_comparison
    (h : finrank ℚ (LinearMap.range (sub (lieRep ℚ n) P).norm) ≤
      finrank (ZMod p) (LinearMap.range (sub (lieRep (ZMod p) n) P).norm)) :
    fixed (sub (lieRep (Zp p) n) P) ≤ LinearMap.range (sub (lieRep (Zp p) n) P).norm := by
  obtain ⟨k,hk,hb⟩ := bound_of_comparison P h
  refine (local_norm_iff p P).mpr ?_
  intro x hx
  refine ⟨k,hk,(ambient_image P _).mp ?_⟩
  apply hb x.val (Fintype.card P : ℤ) (Int.natCast_ne_zero.mpr Fintype.card_ne_zero)
  change ((Fintype.card P : ℤ) • x).val ∈ _
  apply (ambient_image P _).mpr
  refine ⟨x,?_⟩
  rw [norm_apply]
  simp only [show ∀ g, sub (lieRep ℤ n) P g x = x from hx,sum_const,card_univ,
    Nat.cast_smul_eq_nsmul]

end
end CommutingLifts.LieVertices.TraceRank
