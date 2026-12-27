module
public import MultiOrbit.MultiOrbitSaturation

@[expose] public section

open Module
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem relDist_mono_right_of_finite (A : Submodule K V) {B C : Submodule K V}
    (h : B≤C) (hf : relFinite A B) : relDist A C≤relDist A B := by
  have hh:=(relFinite_triangle hf (relFinite_of_le h)).2
  rw [relDist_of_le_zero h,add_zero] at hh
  exact hh

/-- Additivity of directed distance on an actual comparable finite interval. -/
theorem relDist_chain_add {Z Y X : Submodule K V} (hZY : Z≤Y) (hYX : Y≤X)
    (hfin : relFinite X Z) : relDist X Z=relDist X Y+relDist Y Z := by
  have hXZ : commensurable X Z := ⟨hfin,relFinite_of_le (hZY.trans hYX)⟩
  have hYZ : commensurable Y Z := ⟨relFinite_mono_left hYX hfin,relFinite_of_le hZY⟩
  have hXY : commensurable X Y :=
    ⟨(relFinite_triangle hfin (relFinite_of_le hZY)).1,relFinite_of_le hYX⟩
  have hh:=relativeHeight_diff Z X Y ⟨hXZ.2,hXZ.1⟩ ⟨hYZ.2,hYZ.1⟩ hXY
  unfold relativeHeight at hh
  rw [relDist_of_le_zero (hZY.trans hYX),relDist_of_le_zero hZY,relDist_of_le_zero hYX] at hh
  omega

/-- The actual ordered budget splits into kernel and quotient distances,
with any skew-affine mismatch paid by the remaining nonnegative defect.
No finite-dimensional ambient assumption. -/
theorem quotient_kernel_distance_budget (A B K0 : Submodule K V)
    (hf : relFinite A B) :
    relDist (A⊓K0) (B⊓K0)+relDist (A.map K0.mkQ) (B.map K0.mkQ)≤relDist A B := by
  let C:=A⊓B
  let P:=A⊓K0
  let E:=C⊔P
  have hAC : relFinite A C := relFinite_pair_inf (relFinite_of_le le_rfl) hf
  have hEA : E≤A := sup_le inf_le_left inf_le_left
  have hCE : C≤E := le_sup_left
  have hae : relDist A B=relDist A E+relDist E C := by
    rw [←relDist_inf_base A B]
    exact relDist_chain_add hCE hEA hAC
  have hPC : relDist E C=relDist P (B⊓K0) := by
    unfold E
    rw [relDist_sup_base C P,←relDist_inf_base P C,←relDist_inf_base P (B⊓K0)]
    have he : P⊓C=P⊓(B⊓K0) := by unfold P C; ac_rfl
    rw [he]
  have hK : E≤B⊔K0 := sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)
  have hAE : relFinite A E := (relFinite_triangle hAC (relFinite_of_le hCE)).1
  have hmono:=relDist_mono_right_of_finite A hK hAE
  have hquot : relDist (A.map K0.mkQ) (B.map K0.mkQ)=relDist A (B⊔K0) := by
    have hh:=relDist_map K0.mkQ A (B⊔K0) (by rw [Submodule.ker_mkQ]; exact le_sup_right)
    rw [Submodule.map_sup,Submodule.mkQ_map_self,sup_bot_eq] at hh
    exact hh
  rw [hquot,hae,←hPC]
  change _+_≤_
  omega

/-- Finite quotient and finite original ordered distance ensure the
actual kernel distance is finite, so zero is meaningful. -/
theorem kernel_distance_finite (A B K0 : Submodule K V) (hf : relFinite A B) :
    relFinite (A⊓K0) (B⊓K0) := by
  exact relFinite_pair_inf (relFinite_mono_left inf_le_left hf) (relFinite_of_le inf_le_right)

theorem saturated_quotient_kernel_le (A B K0 : Submodule K V)
    (hf : relFinite A B) (k : ℕ) (hAB : relDist A B≤k)
    (hproj : relDist (A.map K0.mkQ) (B.map K0.mkQ)=k) :
    A⊓K0≤B⊓K0 := by
  have hh:=quotient_kernel_distance_budget A B K0 hf
  rw [hproj] at hh
  exact relDist_zero_le _ _ (kernel_distance_finite A B K0 hf) (by omega)

end DotExplore.MultiOrbit

end
