import ProjectionConcrete

/-! The direct linear tests and the gap used by the first-order
nonflat test are open in an eigenbasis chart. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Projection
open Walk Jets Fibre

theorem compound_cont (x : Point) : Continuous (fun A : End => compound A x) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [compound,wedge] <;> fun_prop

def Bright (x : Point) : Prop := ∀ i, x i ≠ 0

theorem bright_near {X : Type*} [TopologicalSpace X] {x : X} {f : X → Point}
    (c : Continuous f) (p : Bright (f x)) :
    ∀ᶠ y in 𝓝 x, Bright (f y) := by
  unfold Bright
  apply eventually_all.mpr
  intro i
  exact ((continuous_apply i).comp c).continuousAt.eventually (isOpen_ne.mem_nhds (p i))

theorem mixed_near {f : End → Point → Point} (c : ∀ x, Continuous (fun A => f A x))
    {A : End} (p : Mixed (f A)) : ∀ᶠ B in 𝓝 A, Mixed (f B) := by
  filter_upwards [bright_near (c ex) p.1,bright_near (c ey) p.2.1,
    bright_near (c ez) p.2.2] with B u v w
  exact ⟨u,v,w⟩

def spectrum : Point := ![3/5,1/2,45/101]

def OrderedGap (d : Point) : Prop :=
  d 1 < d 0 ∧ d 2 < d 1 ∧ d 0 ^ 2 < d 2 ∧ 0 < d 0 ∧ d 0 < 1

theorem order_near : ∀ᶠ d in 𝓝 spectrum, OrderedGap d := by
  have a : ∀ᶠ d in 𝓝 spectrum, d 1 < d 0 := by
    exact (isOpen_lt (continuous_apply 1) (continuous_apply 0)).mem_nhds (by norm_num [spectrum])
  have b : ∀ᶠ d in 𝓝 spectrum, d 2 < d 1 := by
    exact (isOpen_lt (continuous_apply 2) (continuous_apply 1)).mem_nhds (by norm_num [spectrum])
  have c : ∀ᶠ d in 𝓝 spectrum, d 0 ^ 2 < d 2 := by
    exact (isOpen_lt ((continuous_apply 0).pow 2) (continuous_apply 2)).mem_nhds
      (by norm_num [spectrum])
  have e : ∀ᶠ d in 𝓝 spectrum, 0 < d 0 := by
    exact (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by norm_num [spectrum])
  have f : ∀ᶠ d in 𝓝 spectrum, d 0 < 1 := by
    exact (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds (by norm_num [spectrum])
  filter_upwards [a,b,c,e,f] with d p q r s t using ⟨p,q,r,s,t⟩

/-- Coordinates are taken after fixing the first affine map's centre
and diagonalizing its linear part. -/
theorem chart :
    ∀ᶠ z : Point × End × Point in 𝓝 (spectrum,matrices true,offset true),
      OrderedGap z.1 ∧ Bright z.2.2 ∧ Bright (z.2.1 ex) ∧
      ∀ L : System, (∀ x, L false x = diag (z.1 0) (z.1 1) (z.1 2) 1 x) →
        L true = z.2.1 → GeneralPosition L := by
  have all : ∀ᶠ B : End in 𝓝 (matrices true), Mixed B :=
    mixed_near (f := fun B => ⇑B) (fun _ => by fun_prop) all_entries
  have off : Bright (offset true) := by
    intro i
    fin_cases i <;> norm_num [offset,word,branch,right,drift]
  have ad : ∀ᶠ z : Point × End × Point in 𝓝 (spectrum,matrices true,offset true),
      OrderedGap z.1 := continuous_fst.continuousAt.eventually order_near
  have snd : Tendsto (fun z : Point × End × Point => z.2.1)
      (𝓝 (spectrum,matrices true,offset true)) (𝓝 (matrices true)) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have ab : ∀ᶠ z : Point × End × Point in 𝓝 (spectrum,matrices true,offset true),
      Mixed z.2.1 ∧ Mixed (compound z.2.1) :=
    snd.eventually (p := fun B : End => Mixed B ∧ Mixed (compound B))
      (all.and (mixed_near compound_cont all_minors))
  have ao : ∀ᶠ z : Point × End × Point in 𝓝 (spectrum,matrices true,offset true),
      Bright z.2.2 := bright_near (continuous_snd.comp continuous_snd) off
  filter_upwards [ad,ab,ao] with z hd mix ho
  refine ⟨hd,ho,mix.1.1,?_⟩
  intro L e beq
  rw [← beq] at mix
  have pos := (sq_nonneg _).trans_lt hd.2.2.1
  exact general_position (a := z.1 0) (b := z.1 1) (c := z.1 2)
    ⟨hd.1,hd.2.1,pos,e,mix.1⟩ mix.2

end Critical.Cantor.Projection
end
