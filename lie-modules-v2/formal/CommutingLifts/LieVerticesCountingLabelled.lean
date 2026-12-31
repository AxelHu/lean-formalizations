module
public import CommutingLifts.LieVerticesCountingNormalizer
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Transitivity on labelled free actions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin Small.FreeAction

variable {p b n : ℕ}

abbrev Labelled (p b n : ℕ) := FreeHom p b (Sn n) (Letter n)

def relabel (f : Labelled p b n) (g : Sn n) : Labelled p b n := by
  refine ⟨(MulAut.conj g).toMonoidHom.comp f.val,?_⟩
  intro u x hx
  apply f.property u (g⁻¹ x)
  change g (f.val u (g⁻¹ x)) = x at hx
  exact g.injective (hx.trans (g.apply_symm_apply x).symm)

theorem relabel_iff (f h : Labelled p b n) (g : Sn n) :
    relabel f g = h ↔ ∀ u, g * f.val u = h.val u * g := by
  constructor
  · intro he
    subst h
    intro u
    change g * f.val u = g * f.val u * g⁻¹ * g
    rw [inv_mul_cancel_right]
  · intro he
    apply Subtype.ext
    apply MonoidHom.ext
    intro u
    change g * f.val u * g⁻¹ = h.val u
    rw [he,mul_inv_cancel_right]

theorem relabel_mul (f : Labelled p b n) (g k : Sn n) :
    relabel f (g*k) = relabel (relabel f k) g := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro u
  change g*k * f.val u * (g*k)⁻¹ = g * (k * f.val u * k⁻¹) * g⁻¹
  rw [mul_inv_rev]
  simp only [mul_assoc]

theorem free_conjugate (hn : 1 ≤ n) (f h : Labelled p b n) :
    ∃ g : Sn n, relabel f g = h := by
  let := letter_nonempty hn
  let F := MonoidHom.ofInjective f.property.injective
  let H := MonoidHom.ofInjective h.property.injective
  let e := F.symm.trans H
  have hc : Nat.card (Index f.val.range (Letter n)) = Nat.card (Index h.val.range (Letter n)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := f.val.range))
    rw [orbit_product f.property.supported,Nat.card_congr e.toEquiv,orbit_product h.property.supported]
  obtain ⟨t⟩ := Finite.card_eq.mp hc
  let g := (chart f.property.supported).symm.trans
    ((e.toEquiv.prodCongr t).trans (chart h.property.supported))
  refine ⟨g,(relabel_iff f h g).mpr ?_⟩
  intro u
  apply Equiv.ext
  intro x
  obtain ⟨⟨k,i⟩,rfl⟩ := (chart f.property.supported).surjective x
  change g ((F u).val (chart f.property.supported (k,i))) =
    (H u).val (g (chart f.property.supported (k,i)))
  rw [← chart_mul f.property.supported]
  simp only [g,Equiv.trans_apply,Equiv.symm_apply_apply]
  change chart h.property.supported (e (F u * k),t i) =
    (H u).val (chart h.property.supported (e k,t i))
  have he : e (F u) = H u := by simp [e]
  rw [map_mul,he,chart_mul h.property.supported]

end
end CommutingLifts.LieVertices.Counting
