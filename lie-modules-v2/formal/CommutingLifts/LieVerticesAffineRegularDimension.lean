module

public import CommutingLifts.LieVerticesAffineRegularView
public import CommutingLifts.LieVerticesAffineRegularInduction
public import CommutingLifts.LieVerticesTopClasses

/-!
# Equality of dimensions with the bounded flag cohomology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module OrderDual
namespace View

variable {P D : Type} [Lattice P] [BoundedOrder P] [Geometry P]
    [Lattice D] [BoundedOrder D] (d : P ≃o Dᵒᵈ)

open scoped Flags.Complement

variable (K : Type) [Field K] [Fintype P] [Fintype D]

/-- Match the original bounded flags by precisely the same hyperplanes as
in the integral chamber decomposition. No group order formula enters. -/
theorem counted (H : P) :
    ∃ a : Flags.Rule (tag d H) ⊤, a.Single (dim H) ∧
      Fintype.card a.cells = finrank K (B K H) := by
  generalize hd : dim H = n
  induction n generalizing H with
  | zero =>
    have he := dim_bot.mp hd
    subst H
    rw [tag_bot,Nat.cast_zero]
    let a := Flags.Short.singleton (⊤ : D)
    refine ⟨a.rule,Flags.Short.zero _,?_⟩
    rw [a.count le_rfl,(emptyB K hd).finrank_eq,Module.finrank_self]
  | succ n ih =>
    have hn : ¬H ≤ ⊥ := fun he => Nat.succ_ne_zero n
      (hd.symm.trans (dim_bot.mpr (le_bot_iff.mp he)))
    obtain ⟨z,he,hz,_⟩ := Geometry.atom hn
    have hl := (tag_le d).mpr he
    have hc (i : C d H z) : dim (back d i.val) = n :=
      Nat.succ.inj ((split d hz he i).1.gap.symm.trans hd)
    have aux (i : C d H z) :
        ∃ a : Flags.Rule i.val ⊤, a.Single n ∧
          Fintype.card a.cells = finrank K (B K (back d i.val)) := by
      have hh := ih _ (hc i)
      rw [tag_back] at hh
      exact hh
    choose U hu hu' using aux
    let L := fun i : C d H z => (short d hz he i).rule
    have hs (i : C d H z) : tag d H ≤ i.val := i.property.2.ge.trans inf_le_left
    have hm (i : C d H z) : (L i).Single 1 := by
      apply (short d hz he i).one
      intro hh
      have ht := hc i
      rw [← hh,back_tag] at ht
      omega
    have hm' (i : C d H z) : Fintype.card (L i).cells = 1 :=
      (short d hz he i).count (hs i)
    let hA := anti d hz he
    refine ⟨Flags.Complement.glue hl le_top hA L U,?_,?_⟩
    · apply Flags.Complement.concentration hl le_top hA L U (fun _ => 1) hm
      intro i
      rw [show ((n.succ : ℤ)-1) = n by omega]
      exact hu i
    · have : ∀ c : Col H z, Module.Finite K (B K c.val) := fun c => (ordinary_free _ _).2
      rw [← Fintype.card_congr (Flags.Complement.factors hl le_top hA L U),
        Fintype.card_sigma,(cols K hz he).finrank_eq,Module.finrank_pi_fintype]
      simp only [Fintype.card_prod,hm',one_mul,hu']
      exact Fintype.sum_equiv (equivCol d hz he) _ _ (fun _ => rfl)

include d in
theorem equal_rank :
    finrank K (Flags.Cut.H K (⊥ : D) ⊤) = finrank K (B K (⊤ : P)) := by
  have h := counted d K ⊤
  rw [tag_top] at h
  obtain ⟨a,ha,hc⟩ := h
  exact (a.coordinates K ha).finrank_eq.trans ((Module.finrank_pi _).trans hc)

end View

end
end CommutingLifts.LieVertices.AffineRegular
