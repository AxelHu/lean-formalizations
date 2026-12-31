import MahlerCurves.Projection
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Splitting a discrete subgroup along the kernel of a real linear map. -/

noncomputable section
namespace MahlerCurves
open Module Submodule
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def onGroup (f : E →ₗ[ℝ] F) (L : Submodule ℤ E) : L →ₗ[ℤ] F :=
  (f.restrictScalars ℤ).comp L.subtype

def low (f : E →ₗ[ℝ] F) (L : Submodule ℤ E) := (onGroup f L).ker.map L.subtype
def high (f : E →ₗ[ℝ] F) (L : Submodule ℤ E) := (onGroup f L).range

variable (f : E →ₗ[ℝ] F) (L : Submodule ℤ E)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem low_mem (x : E) : x ∈ low f L ↔ x ∈ L ∧ f x = 0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.2,hy⟩
  · rintro ⟨hx,h⟩
    exact ⟨⟨x,hx⟩,h,rfl⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem high_mem (y : F) : y ∈ high f L ↔ ∃ x ∈ L, f x = y := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.2,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem low_le : low f L ≤ L := fun x hx => ((low_mem _ _ x).mp hx).1

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
instance lowDiscrete [DiscreteTopology L] : DiscreteTopology (low f L) :=
  discrete_down (low_le f L)

/- In a prescribed basis for the image, the product decomposition
uses actual lifts. The kernel need not be a coordinate subgroup. -/
omit [FiniteDimensional ℝ F] in
theorem basis_split [DiscreteTopology L] (b : Basis ι ℤ (low f L))
    (c : Basis κ ℤ (high f L)) :
    ∃ y : κ → E, (∀ i, y i ∈ L) ∧ f ∘ y = rows c ∧
    disc L = disc (low f L) * sqVol (out (low f L) ∘ y) ∧
    rk L = rk (low f L) + Fintype.card κ := by
  let t := onGroup f L
  let d : Basis ι ℤ t.ker := b.map (L.equivSubtypeMap t.ker).symm
  let g := c.map t.quotKerEquivRange.symm
  let a := d.sumQuot g
  let y := fun j => rows a (.inr j)
  have he : f ∘ y = rows c := by
    funext j
    change t (a (.inr j)) = ↑(c j)
    rw [← LinearMap.quotKerEquivRange_apply_mk]
    simp [a, Basis.sumQuot_inr,g]
    exact t.quotKerEquivRange.apply_symm_apply (c j)
  have ha : rows a = Sum.elim (rows b) y := by
    funext i
    cases i with
    | inl i =>
      change (a (.inl i) : E) = ↑(b i)
      simp only [a,Basis.sumQuot_inl,d,Basis.map_apply]
      exact congrArg Subtype.val ((L.equivSubtypeMap t.ker).apply_symm_apply (b i))
    | inr i => rfl
  refine ⟨y,fun j => rows_mem a _,he,?_,?_⟩
  · rw [disc_eq a,ha,extend_disc]
  · rw [rk,rk,finrank_eq_card_basis a,finrank_eq_card_basis b,Fintype.card_sum]

theorem disc_contract [DiscreteTopology L] [DiscreteTopology (high f L)]
    (hc : ∀ x, ‖f x‖ ≤ ‖x‖) :
    disc (low f L) * disc (high f L) ≤ disc L ∧
    rk L = rk (low f L) + rk (high f L) := by
  let b := Module.finBasis ℤ (low f L)
  let c := Module.finBasis ℤ (high f L)
  obtain ⟨y,_,he,hv,hr⟩ := basis_split f L b c
  have hh : f ∘ out (low f L) ∘ y = rows c := by
    rw [← he]
    funext j
    exact out_killed f (fun x hx => ((low_mem f L x).mp hx).2) _
  refine ⟨?_,by simpa [rk] using hr⟩
  rw [hv,disc_eq c,← hh]
  exact mul_le_mul_of_nonneg_left (sqVol_contract _ f hc) (disc_pos _).le

end MahlerCurves
