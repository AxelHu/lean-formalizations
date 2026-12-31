module

public import CommutingLifts.LieVerticesSmallOrbits

/-!
# Counting transversals up to simultaneous translation

A section gives a group coordinate on every orbit, with right
translation of all coordinates leaving the represented partition
unchanged. Marking the section by one extra group element embeds
the resulting pairs into the space of all functions on the orbits.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags Flags.Partition
open scoped Flags.Complement

namespace Bounds

variable {n p : ℕ} {P : Subgroup (Sn n)}

theorem sections_bound (h : Supported P (Letter n) p) (a : Letter n) :
    Fintype.card (Sections P (Letter n)) ≤
      Nat.card P ^ (Nat.card (Index P (Letter n)) - 1) := by
  let T := Index P (Letter n)
  let Y := Sections P (Letter n)
  choose f hf using fun (y : Y) (i : T) => transitive y a i.out
  have lookup (y : Y) (g k : P) (i j : T) :
      y.val.val (g • i.out) (k • j.out) ↔ g * f y i = k * f y j := by
    have h₁ := move y.val g (hf y i)
    have h₂ := move y.val k (hf y j)
    rw [← mul_smul] at h₁ h₂
    constructor
    · intro he
      have h₃ := y.val.val.trans h₁ (y.val.val.trans he (y.val.val.symm h₂))
      have h₄ := (block_move a y.val _ _).mpr h₃
      rw [stabilizer_block,MulAction.mem_stabilizer_iff] at h₄
      exact inv_mul_eq_one.mp (h.2.2 _ a h₄)
    · intro he
      rw [he] at h₁
      exact y.val.val.trans (y.val.val.symm h₁) h₂
  let u : Y × P → T → P := fun x i => f x.1 i * x.2
  have hu : Function.Injective u := by
    rintro ⟨y,g⟩ ⟨v,k⟩ he
    have he' (i : T) : f y i * g = f v i * k := congrFun he i
    have sy : y = v := by
      apply Subtype.ext
      apply Subtype.ext
      apply Setoid.ext
      intro x z
      obtain ⟨⟨b,i⟩,rfl⟩ := (FreeAction.chart h).surjective x
      obtain ⟨⟨c,j⟩,rfl⟩ := (FreeAction.chart h).surjective z
      change y.val.val (b • i.out) (c • j.out) ↔ v.val.val (b • i.out) (c • j.out)
      rw [lookup,lookup,← mul_left_inj g,mul_assoc,mul_assoc,he',he',
        ← mul_assoc,← mul_assoc,mul_left_inj]
    subst v
    exact Prod.ext rfl (mul_left_cancel (he' (label P a)))
  have hcard := Nat.card_le_card_of_injective u hu
  rw [Nat.card_prod,Nat.card_fun] at hcard
  have ht : 1 ≤ Nat.card T := @Nat.card_pos T ⟨label P a⟩ _
  have hp : Nat.card P ^ (Nat.card T - 1) * Nat.card P = Nat.card P ^ Nat.card T := by
    rw [← pow_succ,Nat.sub_add_cancel ht]
  rw [← hp] at hcard
  rw [← Nat.card_eq_fintype_card]
  exact Nat.le_of_mul_le_mul_right hcard Nat.card_pos

end Bounds

end
end CommutingLifts.LieVertices.Small
