module
public import CommutingLifts.LieVerticesLocalCut

/-!
# The residual chain representation of a normalizer from local permutation coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential FlagAction

namespace LocalBasis

variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
    {P : Subgroup G} [MulAction P X]

local notation "M" => Matrix X X K
local notation "F" => fixedPoints P X


def Based (P : Subgroup G) [MulAction P X] (ρ : G →* Matrix X X K) : Prop :=
  ∀ a : P, ρ a.val = perm K (toPerm a)

@[instance_reducible]
def conjugation (ρ : G →* Matrix X X K) : MulSemiringAction G (Matrix X X K) where
  smul g a := ρ g * a * ρ g⁻¹
  one_smul a := by
    change ρ 1 * a * ρ 1⁻¹ = a
    rw [inv_one, map_one, one_mul, mul_one]
  mul_smul g h a := by
    change ρ (g * h) * a * ρ (g * h)⁻¹ =
      ρ g * (ρ h * a * ρ h⁻¹) * ρ g⁻¹
    simp only [mul_inv_rev, map_mul, mul_assoc]
  smul_zero g := by
    change ρ g * 0 * ρ g⁻¹ = 0
    rw [mul_zero, zero_mul]
  smul_add g x y := by
    change ρ g * (x + y) * ρ g⁻¹ =
      ρ g * x * ρ g⁻¹ + ρ g * y * ρ g⁻¹
    rw [mul_add, add_mul]
  smul_one g := by
    change ρ g * 1 * ρ g⁻¹ = 1
    rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
  smul_mul g a b := by
    change ρ g * (a * b) * ρ g⁻¹ =
      ρ g * a * ρ g⁻¹ * (ρ g * b * ρ g⁻¹)
    simp only [mul_assoc]
    rw [← mul_assoc (ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]


variable {ρ : G →* Matrix X X K} (hb : Based P ρ)
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)

include hb in
theorem intertwines (g : G) (a b : P) (h : a.val * g = g * b.val) (i j : X) :
    ρ g (a • i) (b • j) = ρ g i j := by
  have e := congrArg ρ h
  rw [map_mul,map_mul,hb a,hb b] at e
  change ρ g (toPerm a i) (toPerm b j) = _
  rw [← right_entry (toPerm b) (ρ g),← e,left_entry]

include hb in
theorem moves (g : NormGroup P) : Moves P (ρ g.val) := by
  constructor
  · intro a
    exact ⟨⟨_,conjugate_mem g a⟩,intertwines hb g.val a _ (by
      change a.val * g.val = g.val * (g.val⁻¹ * a.val * g.val)
      rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul])⟩
  · intro b
    exact ⟨⟨_,(Subgroup.mem_normalizer_iff.mp g.property b.val).mp b.property⟩,
      intertwines hb g.val _ b (by
        change g.val * b.val * g.val⁻¹ * g.val = g.val * b.val
        rw [mul_assoc,inv_mul_cancel,mul_one])⟩

def residual (hb : Based P ρ) (hp : IsPGroup p P) :
    NormGroup P →* Matrix F F K where
  toFun g := cut P (ρ g.val)
  map_one' := by rw [Subgroup.coe_one,map_one,cut_one]
  map_mul' g f := by rw [Subgroup.coe_mul,map_mul,cut_mul hp (moves hb g) (moves hb f)]

include hb in
theorem residual_trivial (a : NormGroup P) (ha : a.val ∈ P) : residual hb hp a = 1 := by
  let b : P := ⟨a.val,ha⟩
  change cut P (ρ b.val) = _
  rw [hb b]
  ext i j
  change perm K (toPerm b) i.val j.val = _
  simp only [perm,Matrix.of_apply,toPerm_apply,j.property b,Matrix.one_apply,Subtype.val_inj]

include hb in
theorem conjugates :
    letI := conjugation ρ
    FixedMatrix.Permutes P X K := by
  intro a x i j
  have e : ρ a.val * x * ρ a.val⁻¹ * perm K (toPerm a) = perm K (toPerm a) * x := by
    rw [← hb a,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  change (ρ a.val * x * ρ a.val⁻¹) (toPerm a i) (toPerm a j) = _
  rw [← right_entry (toPerm a) (ρ a.val * x * ρ a.val⁻¹),e,left_entry]

end LocalBasis

end LieVertices

end
end CommutingLifts
