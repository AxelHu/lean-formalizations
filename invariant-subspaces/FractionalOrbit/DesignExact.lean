module
public import FractionalOrbit.EqualityDesign
public import FractionalOrbit.PackingTheorem

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

/-- Equality in the incidence double-counting bound forces all off-diagonal
column intersections to be exactly t. -/
theorem incidence_exact {J I : Type*} [Fintype J] [Fintype I]
    (a : J → I → ℕ) (r t : ℕ) (htr : t≤r)
    (hbal : Fintype.card I*t+(r-t)=r*r)
    (h01 : ∀ j i, a j i≤1) (hrow : ∀ j, ∑ i,a j i=r)
    (hcol : ∀ i, ∑ j,a j i=r)
    (hinter : ∀ i l, t≤∑ j,min (a j i) (a j l)) :
    ∀ i l, i≠l → ∑ j,min (a j i) (a j l)=t := by
  classical
  let b := fun i l => ∑ j, min (a j i) (a j l)
  have hprod (j : J) (i l : I) : min (a j i) (a j l) = a j i*a j l := by
    have hi : a j i=0 ∨ a j i=1 := by have := h01 j i; omega
    have hl : a j l=0 ∨ a j l=1 := by have := h01 j l; omega
    rcases hi with hi|hi <;> rcases hl with hl|hl <;> simp [hi,hl]
  have hdiag (i : I) : b i i = r := by simpa [b] using hcol i
  have hsum (i : I) : ∑ l,b i l=r*r := by
    dsimp [b]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hrow]
    rw [← Finset.sum_mul,hcol]
  intro i l hil
  let c := fun j : I => t+if j=i then r-t else 0
  have hc (j : I) : c j≤b i j := by
    by_cases he : j=i
    · subst j
      simp [c,hdiag,htr]
    · simpa [c,he,b] using hinter i j
  have hcsum : ∑ j,c j = r*r := by
    simp [c,Finset.sum_add_distrib,hbal]
  change b i l=t
  apply le_antisymm _ (hinter i l)
  by_contra! hh
  have hl : c l < b i l := by simpa [c,Ne.symm hil] using hh
  have hlt : ∑ j,c j < ∑ j,b i j :=
    Finset.sum_lt_sum (fun j _ => hc j) ⟨l,Finset.mem_univ _,hl⟩
  rw [hcsum,hsum] at hlt
  omega

/-- The actual extremal mass produces a square incidence design, with
every column and row of size r and every distinct column pair meeting
in exactly t positions. No representability or finite-field assumptions. -/
def HasIncidenceDesign (r t : ℕ) : Prop :=
  ∃ (m : ℕ), m*t+(r-t)=r*r ∧
    ∃ a : Fin m → Fin m → ℕ,
      (∀ j i,a j i≤1) ∧
      (∀ j,∑ i,a j i=r) ∧
      (∀ i,∑ j,a j i=r) ∧
      (∀ i l,i≠l → ∑ j,min (a j i) (a j l)=t)

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι]

theorem fractional_equality_design (U : ι → Submodule K V) (r t : ℕ)
    (ht : 0<t) (htr : t<r) (hrU : ∀ i,finrank K (U i)=r)
    (hinter : ∀ i j,t≤finrank K (U i ⊓ U j : Submodule K V))
    (x0 : ι → ℚ) (hx0 : ∀ i,0≤x0 i) (hf0 : feasible U x0)
    (heq : ∑ i,x0 i = ((r:ℚ)-1)/(t:ℚ)+1/(r:ℚ)) :
    HasIncidenceDesign r t := by
  classical
  have hr : 0 < r := by omega
  have hI : ∀ i, 0 < finrank K (U i) := by intro i; rw [hrU]; exact hr
  obtain ⟨x, hx, hfx, hge, hnull⟩ := select_best_packing U x0 hI hx0 hf0
  let S : Finset ι := Finset.univ.filter (fun i => 0 < x i)
  let U' : S → Submodule K V := fun i => U i.val
  let w : S → ℚ := fun i => x i.val
  have hw (i : S) : 0 < w i := (Finset.mem_filter.mp i.property).2
  have hsum (g : ι → ℚ) :
      (∑ i : S, x i.val * g i.val) = ∑ i, x i * g i := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => x i * g i)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hzero : x i = 0 := le_antisymm (by
      apply le_of_not_gt
      intro hh
      exact hi (by simp [hh])) (hx i)
    simp [hzero]
  have hsum' : (∑ i : S, w i) = ∑ i, x i := by
    simpa [w] using hsum (fun _ => 1)
  have hroweq (A : Submodule K V) :
      rowValue w (profile U' A) = rowValue x (profile U A) := by
    exact hsum (fun i => (profile U A i : ℚ))
  have hf' : feasible U' w := by
    intro A
    rw [hroweq]
    exact hfx A
  have hnull' : ∀ z : S → ℚ, (∀ A, tight U' w A →
      rowValue z (profile U' A) = 0) → z = 0 := by
    intro z hz
    let zz : ι → ℚ := fun i => if h : i ∈ S then z ⟨i, h⟩ else 0
    have hz0 : ∀ i, x i = 0 → zz i = 0 := by
      intro i hi
      simp [zz, S, hi]
    have hzrow (A : Submodule K V) :
        rowValue zz (profile U A) = rowValue z (profile U' A) := by
      unfold rowValue
      have heq : (∑ i : S, z i * (profile U' A i : ℚ)) =
          ∑ i : S, zz i.val * (profile U A i.val : ℚ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [zz, i.property, U', profile]
      rw [heq, ← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => zz i * (profile U A i : ℚ))]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hi' : i ∉ S := hi
      rw [show zz i = 0 by simp [zz, hi'], zero_mul]
    have hzt (A : Submodule K V) (hAt : tight U x A) :
        rowValue zz (profile U A) = 0 := by
      rw [hzrow]
      apply hz A
      unfold tight at *
      rw [hroweq]
      exact hAt
    have he := hnull zz hz0 hzt
    ext i
    have hh := congrFun he i.val
    simpa [zz, i.property] using hh
  have hmax := fractional_intersecting U r t ht htr.le hrU hinter x hx hfx
  have heq' : ∑ i,w i = ((r:ℚ)-1)/(t:ℚ)+1/(r:ℚ) := by rw [hsum']; linarith
  obtain ⟨_, hm, a, h01, hrow, hcol, hpair⟩ :=
    positive_extreme_incidence U' r t ht htr (fun i => hrU i.val)
      (fun i j => hinter i.val j.val) w hw hf' heq' hnull'
  let m := Fintype.card S
  have hbal : m*t+(r-t)=r*r := by
    have hrQ : (r:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hr
    have htQ : (t:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt ht
    have hQ : (m:ℚ)*(t:ℚ)+((r:ℚ)-t)=(r:ℚ)*r := by
      dsimp [m]
      rw [hm]
      field_simp
      ring
    rw [← Nat.cast_sub htr.le] at hQ
    exact_mod_cast hQ
  have hpair' := incidence_exact a r t htr.le hbal h01 hrow hcol hpair
  let e := (Fintype.equivFin S).symm
  refine ⟨m,hbal,fun j i => a j (e i),fun j i => h01 j (e i), ?_, ?_, ?_⟩
  · intro j
    rw [← hrow j]
    exact Fintype.sum_equiv e (fun i => a j (e i)) (fun l => a j l) (fun _ => rfl)
  · intro i
    exact hcol (e i)
  · intro i l hil
    exact hpair' (e i) (e l) (Equiv.injective e |>.ne hil)

end DotExplore.Packing

end
