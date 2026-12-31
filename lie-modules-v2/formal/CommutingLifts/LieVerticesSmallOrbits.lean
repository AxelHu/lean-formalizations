module

public import CommutingLifts.LieVerticesLieFlags

/-!
# Coordinates for free subgroups on the letters

The orbit label is the actual quotient used in the fixed partition
model. A chart gives both the divisibility of n by the vertex
order and a way to compare two embeddings of the same group.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition MulAction

namespace FreeAction

variable {n p : ℕ} {P Q : Subgroup (Sn n)}

def chart (h : Supported P (Letter n) p) : (P × Index P (Letter n)) ≃ Letter n :=
  Equiv.ofBijective (fun v => v.1 • v.2.out) (by
    constructor
    · rintro ⟨g,i⟩ ⟨k,j⟩ he
      change g • i.out = k • j.out at he
      have hq := congrArg (label P) he
      rw [label_move,label_move] at hq
      have hij : i = j := (Quotient.out_eq i).symm.trans (hq.trans (Quotient.out_eq j))
      subst j
      have he' : k⁻¹ * g = 1 := h.2.2 _ i.out (by rw [mul_smul,he,inv_smul_smul])
      rw [← inv_mul_eq_one.mp he']
    · intro x
      have he : label P x = label P (label P x).out := (Quotient.out_eq _).symm
      obtain ⟨g,hg⟩ := (label_iff _ _).mp he
      exact ⟨(g,label P x),hg⟩)

theorem chart_mul (h : Supported P (Letter n) p) (g k : P) (a : Index P (Letter n)) :
    chart h (g*k,a) = g.val (chart h (k,a)) :=
  mul_smul g k a.out

theorem orbit_product (h : Supported P (Letter n) p) :
    Nat.card P * Nat.card (Index P (Letter n)) = n := by
  rw [← Nat.card_prod,Nat.card_congr (chart h),Nat.card_eq_fintype_card,
    Fintype.card_coe,Nat.card_Icc]
  simp

theorem order_divides (h : Supported P (Letter n) p) : Nat.card P ∣ n :=
  ⟨_,(orbit_product h).symm⟩

theorem conjugator (h : Supported P (Letter n) p) (h' : Supported Q (Letter n) p)
    (e : P ≃* Q) : ∃ u : Sn n, ∀ x : Sn n, x ∈ Q ↔ u⁻¹ * x * u ∈ P := by
  have hq : Nat.card (Index P (Letter n)) = Nat.card (Index Q (Letter n)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P))
    rw [orbit_product h,Nat.card_congr e.toEquiv,orbit_product h']
  let t := Classical.choice (Finite.card_eq.mp hq)
  let u := (chart h).symm.trans ((e.toEquiv.prodCongr t).trans (chart h'))
  have hu (g : P) : u * g.val = (e g).val * u := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨k,i⟩,rfl⟩ := (chart h).surjective x
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,← chart_mul h]
    simp only [u,Equiv.trans_apply,Equiv.symm_apply_apply]
    change chart h' (e (g*k),t i) = (e g).val (chart h' (e k,t i))
    rw [map_mul,chart_mul h']
  refine ⟨u,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · obtain ⟨g,hg⟩ := e.surjective ⟨x,hx⟩
    have ht := hu g
    rw [hg] at ht
    change u * g.val = x * u at ht
    rw [mul_assoc,← ht,inv_mul_cancel_left]
    exact g.property
  · let g : P := ⟨_,hx⟩
    have ht : u * (u⁻¹ * x * u) = (e g).val * u := hu g
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at ht
    rw [mul_right_cancel ht]
    exact (e g).property

end FreeAction

end
end CommutingLifts.LieVertices.Small
