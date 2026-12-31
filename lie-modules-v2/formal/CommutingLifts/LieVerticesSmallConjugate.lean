module

public import CommutingLifts.LieVerticesSmallVertexOrder

/-!
# Transporting a vertex to a chosen representative

Conjugate subgroups are compared on ordinary left cosets. No
identification of quotient groups or normality hypothesis is used.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Module MulAction

variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
    {e : invariantRing G A} {P Q : Subgroup G}


section

variable (g : G) (hg : ∀ x : G, x ∈ P ↔ g⁻¹ * x * g ∈ Q)

include hg

omit [Fintype G] in
private theorem backwards (q : Q) : g * q.val * g⁻¹ ∈ P := by
  rw [hg]
  simp [mul_assoc]

omit [Fintype G] in
theorem conjugate_cosets : ∃ f : (G ⧸ P) ≃ (G ⧸ Q),
    ∀ x : G, f (x : G ⧸ P) = ((x * g : G) : G ⧸ Q) := by
  let h (q : G ⧸ P) := ((rep q * g : G) : G ⧸ Q)
  have he (x y : G) :
      ((x*g : G) : G ⧸ Q) = ((y*g : G) : G ⧸ Q) ↔ (x : G ⧸ P) = (y : G ⧸ P) := by
    rw [QuotientGroup.eq,QuotientGroup.eq,hg (x⁻¹ * y),mul_inv_rev]
    simp only [mul_assoc]
  have hv (x : G) : h (x : G ⧸ P) = ((x * g : G) : G ⧸ Q) := (he _ _).mpr (rep_mk _)
  have hi : Function.Injective h := by
    intro a b hab
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
    rw [hv,hv] at hab
    exact (he x y).mp hab
  have hs : Function.Surjective h := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨((x*g⁻¹ : G) : G ⧸ P),by rw [hv,inv_mul_cancel_right]⟩
  exact ⟨Equiv.ofBijective h ⟨hi,hs⟩,hv⟩

theorem trace_conjugate (ht : Traced P e) : Traced Q e := by
  obtain ⟨x,rfl⟩ := ht
  let y : invariantRing Q A := ⟨g⁻¹ • x.val,by
    intro q
    have hh := invariant (x := x) (⟨_,backwards g hg q⟩ : P)
    rw [Subgroup.smul_def] at hh
    rw [Subgroup.smul_def,← mul_smul]
    calc
      _ = g⁻¹ • ((g * q.val * g⁻¹) • x.val) := by
        rw [← mul_smul,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]
      _ = _ := by rw [hh]⟩
  obtain ⟨f,hf⟩ := conjugate_cosets g hg
  refine ⟨y,?_⟩
  apply Subtype.ext
  change ∑ q : G ⧸ Q, translates y q = ∑ q : G ⧸ P, translates x q
  rw [← Equiv.sum_comp f]
  refine sum_congr rfl fun q _ => ?_
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  rw [hf,translates_mk,translates_mk]
  change (a * g) • (g⁻¹ • x.val) = a • x.val
  rw [← mul_smul,mul_inv_cancel_right]

theorem vertex_conjugate [StablePowers A] (he : Primitive e) (hp : AtVertex P e) :
    AtVertex Q e := by
  apply vertex_of_order_min he hp (trace_conjugate g hg hp.1)
  let f (q : Q) : P := ⟨_,backwards g hg q⟩
  exact Nat.card_le_card_of_injective f (fun x y h =>
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h))))

end

end
end CommutingLifts.LieVertices.Small
