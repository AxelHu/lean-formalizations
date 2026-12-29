import ProjectionChart

/-! An open set of ordered matrix pairs in eigenbasis coordinates.
For nearby pairs the second generator is strictly above the first in
every entry, giving monotonicity in the Bernoulli parameter. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Projection Jets

abbrev Params := Point × End × Point
def base : Params := (Projection.spectrum,matrices true,Projection.offset true)

def diagonal (d : Point) : End :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x i => d i * x i
       map_add' := by intro x y; ext i; simp [mul_add]
       map_smul' := by intro c x; ext i; simp; ring } : Point →ₗ[ℝ] Point)

theorem diagonal_apply (d x : Point) (i : Fin 3) : diagonal d x i = d i * x i := rfl

def system (z : Params) : Projection.System
  | false => diagonal z.1
  | true => z.2.1

def shift (z : Params) : Bool → Point
  | false => 0
  | true => z.2.2

theorem in_coordinates (z : Params) (x : Point) :
    system z false x = diag (z.1 0) (z.1 1) (z.1 2) 1 x := by
  ext i
  fin_cases i <;> simp [system,diagonal_apply,diag]

theorem base_matrix (i : Bool) : system base i = matrices i := by
  cases i
  · ext x : 1
    rw [in_coordinates,left_matrix]
    rfl
  rfl

def EntryClose (z : Params) (v : Point) :=
  ∀ i, diagonal z.1 v i < z.2.1 v i ∧ z.2.1 v i < diagonal z.1 v i + 1/1000

structure Small (z : Params) : Prop where
  first : 59/100 < z.1 0 ∧ z.1 0 < 605/1000
  middle : 49/100 < z.1 1 ∧ z.1 1 < 505/1000
  last : 44/100 < z.1 2 ∧ z.1 2 < 455/1000
  colx : EntryClose z ex
  coly : EntryClose z ey
  colz : EntryClose z ez
  bias : ∀ i, 999/1000 < z.2.2 i ∧ z.2.2 i < 1001/1000
  regular : GeneralPosition (system z)


theorem entry_near (v : Point) (hv : EntryClose base v) :
    ∀ᶠ z in 𝓝 base, EntryClose z v := by
  unfold EntryClose
  apply eventually_all.mpr
  intro i
  have p : Continuous (fun z : Params => diagonal z.1 v i) := by
    simp only [diagonal_apply]
    fun_prop
  have q : Continuous (fun z : Params => z.2.1 v i) := by fun_prop
  have a : ∀ᶠ z in 𝓝 base, diagonal z.1 v i < z.2.1 v i :=
    (isOpen_lt p q).mem_nhds (hv i).1
  exact a.and ((isOpen_lt q (p.add (continuous_const (y := 1/1000)))).mem_nhds (hv i).2)

theorem nearby : ∀ᶠ z in 𝓝 base, Small z := by
  have x : EntryClose base ex := by
    intro i
    fin_cases i <;> norm_num [base,diagonal_apply,Projection.spectrum,right_matrix,ex,drift]
  have y : EntryClose base ey := by
    intro i
    fin_cases i <;> norm_num [base,diagonal_apply,Projection.spectrum,right_matrix,ey,drift]
  have t : EntryClose base ez := by
    intro i
    fin_cases i <;> norm_num [base,diagonal_apply,Projection.spectrum,right_matrix,ez,drift]
  have at_coord {f : Params → ℝ} {l u : ℝ} (c : Continuous f) (h : l < f base ∧ f base < u) :
      ∀ᶠ z in 𝓝 base, l < f z ∧ f z < u :=
    c.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)
  have c (i : Fin 3) : Continuous (fun z : Params => z.1 i) := by fun_prop
  have a := at_coord (c 0) (l := 59/100) (u := 605/1000) (by norm_num [base,Projection.spectrum])
  have b := at_coord (c 1) (l := 49/100) (u := 505/1000) (by norm_num [base,Projection.spectrum])
  have d := at_coord (c 2) (l := 44/100) (u := 455/1000) (by norm_num [base,Projection.spectrum])
  have e : ∀ᶠ z in 𝓝 base, ∀ i, 999/1000 < z.2.2 i ∧ z.2.2 i < 1001/1000 := by
    apply eventually_all.mpr
    intro i
    exact at_coord (f := fun z => z.2.2 i) (by fun_prop)
      (by fin_cases i <;> norm_num [base,Projection.offset,word,branch,right,drift])
  filter_upwards [a,b,d,entry_near _ x,entry_near _ y,entry_near _ t,e,Projection.chart] with z l m r p q s bnd spec
  exact ⟨l,m,r,p,q,s,bnd,spec.2.2.2 (system z) (in_coordinates z) rfl⟩

end Critical.Cantor.Near
end
