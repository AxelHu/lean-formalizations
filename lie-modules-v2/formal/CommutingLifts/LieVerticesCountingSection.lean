module
public import CommutingLifts.LieVerticesCountingFibre

/-!
# Transport in a transitive action on the blocks
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

namespace Blocks

variable {E C G X : Type} [Group E] [Group C] [Group G] [MulAction G X]
    {t : E →* C}

structure Section (t : E →* C) where
  lift : C → E
  projects : ∀ i, t (lift i) = i
  unit : lift 1 = 1

theorem section_exists (ht : Function.Surjective t) : Nonempty (Section t) := by
  choose s hs using ht
  refine ⟨⟨fun i => if i = 1 then 1 else s i,?_,by simp⟩⟩
  intro i
  split
  next h => rw [map_one,h]
  next => exact hs i

abbrev Gauges (C G : Type) [Group C] := {i : C // i ≠ 1} → G

def atBlock (f : Gauges C G) (i : C) : G :=
  if h : i = 1 then 1 else f ⟨i,h⟩

theorem at_identity (f : Gauges C G) : atBlock f 1 = 1 := by simp [atBlock]

def first (w : Fibre G X t) : Maps t.ker G X :=
  ⟨MonoidHom.mk' (fun u : t.ker => coeff w u.val 1) (fun u v => by
    change coeff w (u.val * v.val) 1 = _
    rw [coeff_mul,show t v.val = 1 from v.property,one_mul]),
    fun u x h => Subtype.ext (coeff_free w u.val u.property 1 x h)⟩

namespace Section

variable (s : Section t)

def residual (u : E) (i : C) : t.ker :=
  ⟨(s.lift (t u * i))⁻¹ * u * s.lift i, by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,s.projects,s.projects,
      mul_assoc,inv_mul_cancel]⟩

theorem residual_mul (u v : E) (i : C) :
    s.residual (u*v) i = s.residual u (t v * i) * s.residual v i := by
  apply Subtype.ext
  simp only [residual,Subgroup.coe_mul,map_mul,mul_assoc,mul_inv_cancel_left]

theorem residual_first (u : t.ker) : s.residual u.val 1 = u := by
  apply Subtype.ext
  simp only [residual, show t u.val = 1 from u.property, one_mul, s.unit, inv_one, mul_one]

theorem residual_lift (i : C) : s.residual (s.lift i) 1 = 1 := by
  apply Subtype.ext
  simp only [residual, s.projects,mul_one,s.unit,inv_mul_cancel,Subgroup.coe_one]

theorem residual_detects (u : E) (hu : t u = 1) (i : C)
    (h : s.residual u i = 1) : u = 1 := by
  have he := congrArg Subtype.val h
  change (s.lift (t u * i))⁻¹ * u * s.lift i = 1 at he
  rw [hu,one_mul,mul_assoc,inv_mul_eq_one] at he
  exact mul_right_cancel (he.symm.trans (one_mul _).symm)

def labels (w : Fibre G X t) : Gauges C G :=
  fun i => coeff w (s.lift i.val) 1

theorem read_label (w : Fibre G X t) (i : C) :
    atBlock (s.labels w) i = coeff w (s.lift i) 1 := by
  by_cases h : i = 1
  · rw [h,at_identity,s.unit,coeff_one]
  · simp [atBlock,h,labels]

theorem factor (w : Fibre G X t) (u : E) (i : C) :
    coeff w u i = atBlock (s.labels w) (t u * i) *
      (first w).val (s.residual u i) * (atBlock (s.labels w) i)⁻¹ := by
  have he : u * s.lift i = s.lift (t u * i) * (s.residual u i).val := by
    simp [residual,mul_assoc]
  have h := congrArg (fun a => coeff w a 1) he
  rw [coeff_mul,s.projects,mul_one,coeff_mul w (s.lift (t u * i)),
    show t (s.residual u i).val = 1 from (s.residual u i).property,one_mul] at h
  rw [s.read_label,s.read_label]
  exact eq_mul_inv_iff_mul_eq.mpr h

end Section
end Blocks

end
end CommutingLifts.LieVertices.Counting
