module
public import CommutingLifts.LieVerticesCountingSection

/-!
# Reconstructing the action from one block and the transport labels
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

namespace Blocks

variable {E C G X : Type} [Group E] [Group C] [Group G] [MulAction G X]
    {t : E →* C}

namespace Section

variable (s : Section t) (f : Gauges C G) (a : Maps t.ker G X)

def build : Fibre G X t :=
  assemble t (fun u i => atBlock f (t u * i) *
    a.val (s.residual u i) * (atBlock f i)⁻¹) (by
      intro u v i
      rw [s.residual_mul,map_mul,map_mul]
      simp only [mul_assoc,inv_mul_cancel_left]) (by
      intro u hu i x h
      apply s.residual_detects u hu i
      apply a.property _ ((atBlock f i)⁻¹ • x)
      rw [hu,one_mul,mul_smul,mul_smul] at h
      exact (eq_inv_smul_iff.mpr h))

theorem coeff_build (u : E) (i : C) :
    coeff (s.build f a) u i =
      atBlock f (t u * i) * a.val (s.residual u i) * (atBlock f i)⁻¹ := rfl

theorem first_build : first (s.build f a) = a := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro u
  change coeff (s.build f a) u.val 1 = a.val u
  rw [s.coeff_build, s.residual_first, show t u.val = 1 from u.property,
    one_mul,at_identity,one_mul,inv_one,mul_one]

theorem labels_build : s.labels (s.build f a) = f := by
  funext i
  change coeff (s.build f a) (s.lift i.val) 1 = _
  rw [s.coeff_build,s.residual_lift,map_one,s.projects,mul_one,at_identity,inv_one,
    mul_one,mul_one]
  simp [atBlock,i.property]

def classification (G X : Type) [Group G] [MulAction G X] :
    Fibre G X t ≃ Gauges C G × Maps t.ker G X where
  toFun w := (s.labels w,first w)
  invFun z := s.build z.1 z.2
  left_inv w := fibre_ext (fun u i => (s.factor w u i).symm)
  right_inv _ := Prod.ext (s.labels_build _ _) (s.first_build _ _)

end Section

theorem gauge_order (C G : Type) [Group C] [Finite C] [Finite G] :
    Nat.card (Gauges C G) = Nat.card G ^ (Nat.card C - 1) := by
  let := Fintype.ofFinite C
  have hc : Nat.card {x : C // x ≠ 1} = Nat.card C - 1 := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl
      (fun x : C => x = 1)]
    have h : Fintype.card {x : C // x = 1} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨1,rfl⟩, fun x => Subtype.ext x.property⟩
    rw [h]
  rw [Gauges,Nat.card_fun,hc]

theorem transitive_count (G X : Type) [Group G] [MulAction G X]
    [Finite G] [Finite C] [Finite E] (ht : Function.Surjective t) :
    Nat.card (Fibre G X t) =
      Nat.card G ^ (Nat.card C - 1) * Nat.card (Maps t.ker G X) := by
  obtain ⟨s⟩ := section_exists ht
  let := maps_finite t.ker G X
  rw [Nat.card_congr (s.classification G X),Nat.card_prod,gauge_order]

end Blocks

end
end CommutingLifts.LieVertices.Counting
