module

public import CommutingLifts.LieVerticesSmithDenominator

/-!
# Norms commute with the integral embedding

A local norm preimage yields a norm preimage for an integral
prime-to-p multiple. Conversely clear the invariant, lift it
integrally, and divide by the resulting unit.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Dynkin Norms

variable (p : ℕ) [Fact p.Prime] {n : ℕ} (P : Subgroup (Sn n))

theorem localLie_smul (d : ℤ) (x : integralLie n) :
    localLie p n (d • x) = (d : Zp p) • localLie p n x := by
  rw [map_smul]
  exact (Int.cast_smul_eq_zsmul (Zp p) d (localLie p n x)).symm

theorem localLie_fixed {x : integralLie n} :
    localLie p n x ∈ fixed (sub (lieRep (Zp p) n) P) ↔ x ∈ fixed (sub (lieRep ℤ n) P) := by
  constructor
  · exact fun h g => localLie_injective p n ((localLie_move p n g.val x).trans (h g))
  · exact fun h g => (localLie_move p n g.val x).symm.trans (congrArg (localLie p n) (h g))

theorem localLie_norm (x : integralLie n) :
    localLie p n ((sub (lieRep ℤ n) P).norm x) =
      (sub (lieRep (Zp p) n) P).norm (localLie p n x) := by
  rw [norm_apply,norm_apply,map_sum]
  exact sum_congr rfl fun g _ => localLie_move p n g.val x

theorem local_norm_iff :
    fixed (sub (lieRep (Zp p) n) P) ≤ LinearMap.range (sub (lieRep (Zp p) n) P).norm ↔
    ∀ x : integralLie n, x ∈ fixed (sub (lieRep ℤ n) P) →
      ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ d • x ∈ LinearMap.range (sub (lieRep ℤ n) P).norm := by
  constructor
  · intro h x hx
    obtain ⟨z,hz⟩ := h ((localLie_fixed p P).mpr hx)
    obtain ⟨d,hd,y,hy⟩ := clear_lie p z
    refine ⟨d,hd,y,localLie_injective p n ?_⟩
    rw [localLie_norm,hy,map_smul,hz,localLie_smul]
  · intro h x hx
    obtain ⟨d,hd,y,hy⟩ := clear_lie p x
    have hy' := (localLie_fixed p P).mp (hy.symm ▸
      (fixed (sub (lieRep (Zp p) n) P)).smul_mem (d : Zp p) hx)
    obtain ⟨e,he,v,hv⟩ := h y hy'
    obtain ⟨u,hu⟩ := (zp_unit p he).mul (zp_unit p hd)
    refine ⟨(u⁻¹).val • localLie p n v,?_⟩
    rw [map_smul,← localLie_norm,hv,localLie_smul,hy,smul_smul (e : Zp p),
      ← hu,smul_smul]
    simp

end
end CommutingLifts.LieVertices.Smith
