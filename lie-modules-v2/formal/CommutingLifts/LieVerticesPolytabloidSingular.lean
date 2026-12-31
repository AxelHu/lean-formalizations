module

public import CommutingLifts.LieVerticesPolytabloidRight
public import CommutingLifts.LieVerticesPolytabloidRegular

/-!
# Vanishing for a shape with at least p equal positive rows
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Matrix
open scoped Classical

variable {K : Type} [Field K]

private theorem coset_sum_zero {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (h : (Fintype.card H : K) = 0) (u : G → K)
    (hu : ∀ g q, q ∈ H → u (g * q) = u g) : ∑ g, u g = 0 := by
  let π : G → G ⧸ H := QuotientGroup.mk
  rw [← Fintype.sum_fiberwise π]
  apply sum_eq_zero
  intro a _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  let e : H ≃ {x // π x = π g} := {
    toFun := fun q => ⟨g * q.val, QuotientGroup.mk_mul_of_mem _ q.property⟩
    invFun := fun x => ⟨g⁻¹ * x.val, QuotientGroup.eq.mp x.property.symm⟩
    left_inv := fun q => Subtype.ext (inv_mul_cancel_left g q.val)
    right_inv := fun x => Subtype.ext (mul_inv_cancel_left g x.val) }
  rw [← Equiv.sum_comp e (fun x => u x.val)]
  change ∑ q : H, u (g * q.val) = 0
  have he (q : H) := hu g q.val q.property
  simp only [he, sum_const, card_univ, nsmul_eq_mul, h, zero_mul]

private theorem row_sum_zero {G A : Type} [Group G] [Fintype G] [Fintype A] [DecidableEq A]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hc : p ≤ Fintype.card A)
    (e : Equiv.Perm A →* G) (he : Function.Injective e) (u : G → K)
    (hu : ∀ g q, q ∈ e.range → u (g * q) = u g) : ∑ g, u g = 0 := by
  have hd : (Fintype.card e.range : K) = 0 := by
    rw [CharP.cast_eq_zero_iff K p,
      ← Fintype.card_congr (MonoidHom.ofInjective he).toEquiv, Fintype.card_perm]
    exact Nat.dvd_factorial (Fact.out : p.Prime).pos hc
  exact coset_sum_zero e.range hd u hu

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem singular_pair (h : ¬ t.Regular p) (g : Sn n) :
    t.pair (t.poly K) (t.orbit K g).val = 0 := by
  unfold Regular at h
  push Not at h
  obtain ⟨w, hw, hc⟩ := h
  rw [t.term_sum]
  exact row_sum_zero (A := t.RowsOf w) p hc (t.rowSym w) (t.rowSym_injective w hw)
    (t.term K g) (fun c q hq => t.term_right K g c q hq)

/-- If a positive row length occurs at least `p` times then the restricted
form is identically zero. -/
theorem singular_radical (h : ¬ t.Regular p) : t.radical K = ⊤ := by
  have hs : t.seed K ∈ t.radical K := by
    apply (t.mem_radical _).mpr
    intro y
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
    rw [← ha]
    clear ha
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [t.pair_smul]
      exact t.singular_pair K p h g⁻¹
    | add a b ha hb =>
      rw [add_smul, pair, map_add, add_dotProduct, ← pair, ← pair, ha, hb, add_zero]
    | smul r a ha =>
      rw [smul_assoc, pair, map_smul, smul_dotProduct, ← pair, ha, smul_zero]
  apply top_unique
  intro y _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
  rw [← show a • t.seed K = y from Subtype.ext ha]
  exact (t.radical K).smul_mem a hs

theorem nontrivial_iff_regular :
    Nontrivial (t.SimpleQuot K) ↔ t.Regular p := by
  refine ⟨?_, t.regular_nontrivial K p⟩
  intro h
  by_contra hs
  exact Submodule.Quotient.nontrivial_iff.mp h (t.singular_radical K p hs)

theorem gram_pos_iff_regular {I : Type} [Fintype I] {f : I → Sn n} (hf : t.Full K f) :
    0 < ((t.B K f)ᵀ * t.B K f).rank ↔ t.Regular p := by
  let _ := t.finite_quotient K
  rw [t.dimension K hf, finrank_pos_iff, t.nontrivial_iff_regular K p]

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
