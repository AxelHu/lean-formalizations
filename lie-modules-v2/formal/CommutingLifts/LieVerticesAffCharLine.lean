module
public import CommutingLifts.LieVerticesAffCharQuotient

/-!
# The quotient line and its distinguished nonzero linear form
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Module
open scoped Flags.Flat.Shift

variable {G V R : Type} [Group G] [AddCommGroup V] [CommRing R] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] (s : Flags.Flat.Shift G V) (hs : Function.Bijective s.move)
    (χ : G →* Rˣ)

variable [IsDomain R] (h : Source.Elementary G p) (g : G) (hg : χ g ≠ 1)

omit [Fact p.Prime] [Module (ZMod p) V] in
theorem shift_pow (x : G) (i : ℕ) : s.move (x^i) = i • s.move x := by
  induction i with
  | zero => rw [pow_zero,zero_smul,s.one]
  | succ i hi => rw [pow_succ,s.add,hi,succ_nsmul]

def lineBasis (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) :
    ZMod p ≃ₗ[ZMod p] (V ⧸ hyperplane s χ p) := by
  let q := quotientShift (p := p) s χ
  have hq := quotient_regular (p := p) s hs χ
  let v := q.move (g : G ⧸ χ.ker)
  let l := (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p).smulRight v
  have hn : v ≠ 0 := by
    intro he
    exact hg ((QuotientGroup.eq_one_iff g).mp (hq.1 (he.trans q.one.symm)))
  refine LinearEquiv.ofBijective l ⟨smul_left_injective (ZMod p) hn,?_⟩
  intro w
  obtain ⟨c,rfl⟩ := hq.2 w
  obtain ⟨i,_,rfl⟩ := generator h χ g hg c
  exact ⟨(i : ZMod p),by
    change (i : ZMod p) • v = q.move ((g : G ⧸ χ.ker)^i)
    rw [Nat.cast_smul_eq_nsmul,shift_pow]⟩

theorem line_at (t : ZMod p) :
    lineBasis s χ hs h g hg t = t • (hyperplane s χ p).mkQ (s.move g) := rfl

include h hs hg in
theorem line_rank : finrank (ZMod p) (V ⧸ hyperplane s χ p) = 1 :=
  (lineBasis s χ hs h g hg).symm.finrank_eq.trans (finrank_self _)

def form (hs : Function.Bijective s.move) (h : Source.Elementary G p)
    (g : G) (hg : χ g ≠ 1) : V →ₗ[ZMod p] ZMod p :=
  (lineBasis s χ hs h g hg).symm.toLinearMap.comp (hyperplane s χ p).mkQ

theorem form_zero (v : V) : form s χ hs h g hg v = 0 ↔ v ∈ hyperplane s χ p := by
  rw [form,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,map_eq_zero_iff _ (LinearEquiv.injective _),
    ← LinearMap.mem_ker,Submodule.ker_mkQ]

theorem form_one : form s χ hs h g hg (s.move g) = 1 := by
  apply (lineBasis s χ hs h g hg).injective
  rw [form,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,line_at,one_smul]

theorem character_form (x : G) : χ x = (χ g) ^ (form s χ hs h g hg (s.move x)).val := by
  obtain ⟨i,hi,he⟩ := generator h χ g hg (x : G ⧸ χ.ker)
  have hs' : (i : ZMod p) = form s χ hs h g hg (s.move x) := by
    apply (lineBasis s χ hs h g hg).injective
    rw [form,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,line_at,
      Nat.cast_smul_eq_nsmul,← shift_mk,← shift_pow,he,shift_mk]
  rw [← hs',ZMod.val_natCast_of_lt hi,← QuotientGroup.kerLift_mk χ x,← he,map_pow,
    QuotientGroup.kerLift_mk]

end
end CommutingLifts.LieVertices.AffChar
