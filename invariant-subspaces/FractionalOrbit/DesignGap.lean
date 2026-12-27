module
public import FractionalOrbit.DesignExact

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι]

/-- Without an incidence design at an integral theoretical dimension v,
the maximal support loses at least one dimension, producing an explicit
uniform strict improvement of the fractional mass. -/
theorem fractional_no_design (U : ι → Submodule K V) (r t v : ℕ)
    (ht : 0<t) (htr : t<r) (hv : 1<v)
    (hvα : (v:ℚ)=(r:ℚ)*(((r:ℚ)-1)/(t:ℚ)+1/(r:ℚ)))
    (hno : ¬ HasIncidenceDesign r t)
    (hrU : ∀ i,finrank K (U i)=r)
    (hinter : ∀ i j,t≤finrank K (U i ⊓ U j : Submodule K V))
    (x0 : ι → ℚ) (hx0 : ∀ i,0≤x0 i) (hf0 : feasible U x0) :
    ∑ i,x0 i ≤ (r:ℚ)*(v-1:ℕ)/((t:ℚ)*(v-1:ℕ)+((r:ℚ)-t)) := by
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
  have hrt : (0:ℚ)<(r:ℚ)-(t:ℚ) := sub_pos.mpr (by exact_mod_cast htr)
  have hrQ : (0:ℚ)<r := by exact_mod_cast hr
  have htQ : (0:ℚ)<t := by exact_mod_cast ht
  let b : ℚ := (r:ℚ)-t
  let n : ℚ := ((v-1 : ℕ) : ℚ)
  have hn : 0<n := by change (0:ℚ)<((v-1:ℕ):ℚ); exact_mod_cast (show 0<v-1 by omega)
  have hβ : 0 ≤ (r:ℚ)*n/((t:ℚ)*n+b) := by dsimp [b]; positivity
  by_cases hz : ∑ i,x i = 0
  · have h : ∑ i,x0 i ≤ 0 := hge.trans_eq hz
    exact h.trans hβ
  have hmax := fractional_intersecting U r t ht htr.le hrU hinter x hx hfx
  have hstrict : ∑ i,x i < ((r:ℚ)-1)/(t:ℚ)+1/(r:ℚ) :=
    lt_of_le_of_ne hmax (fun he => hno (fractional_equality_design U r t ht htr hrU hinter x hx hfx he))
  let X : ℚ := ∑ i,w i
  have hX : 0<X := by
    change 0<∑ i : S,w i
    rw [hsum']
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hx i)) (Ne.symm hz)
  have hmass : (r:ℚ)*X < v := by
    rw [hvα]
    apply mul_lt_mul_of_pos_left _ hrQ
    simpa [X,hsum'] using hstrict
  obtain ⟨A,hA,htop,⟨k,rows,d,hrows,hdim,hle,hpair,hcols,hann⟩⟩ :=
    overlap_rows_all U' w hw hf'
  let M : (S → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun z j => rowValue z (rows j)
      map_add' := by
        intro z z'
        ext j
        exact (rowLinear (rows j)).map_add z z'
      map_smul' := by
        intro c z
        ext j
        exact (rowLinear (rows j)).map_smul c z }
  have hM : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    apply hnull' z
    intro C hC
    exact hann z (fun j => congrFun hz j) C (htop C hC) hC
  have hcard : Fintype.card S ≤ k := by
    have hh := LinearMap.finrank_le_finrank_of_injective hM
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hh
  have hkd : k ≤ finrank K A := by
    rw [← hdim]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun j _ => (hrows j).1)
  have hAR : (finrank K A:ℚ) ≤ (r:ℚ)*X := by
    rw [← show rowValue w (profile U' A) = (finrank K A:ℚ) from hA]
    unfold rowValue X
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      rw [mul_comm (r:ℚ)]
      apply mul_le_mul_of_nonneg_left _ (hw i).le
      exact_mod_cast (show profile U' A i ≤ r from
        (Submodule.finrank_mono (inf_le_left : U' i ⊓ A ≤ U' i)).trans_eq (hrU i.val)))
  have hAv : finrank K A < v := by exact_mod_cast hAR.trans_lt hmass
  have hSm : (Fintype.card S:ℚ) ≤ n := by
    change (Fintype.card S:ℚ) ≤ ((v-1:ℕ):ℚ)
    exact_mod_cast (show Fintype.card S ≤ v-1 by omega)
  have hsingle (i : S) : (t:ℚ)*X+b*w i≤r := by
    have hsum : (∑ j ∈ Finset.univ.erase i, w j*(t:ℚ)) ≤
          ∑ j ∈ Finset.univ.erase i, w j*(profile U' (U' i) j:ℚ) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast hinter j.val i.val) (hw j).le)
    have hi := hf' (U' i)
    unfold rowValue at hi
    have hdiag : profile U' (U' i) i = r := by
      unfold profile; rw [show U' i ⊓ U' i = U' i from inf_idem _]; exact hrU i.val
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),hdiag,
      show finrank K (U' i)=r from hrU i.val] at hi
    rw [← Finset.sum_mul] at hsum
    have hh := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
    unfold X b
    rw [← hh]
    linarith
  have hR : 0 ≤ (r:ℚ)-(t:ℚ)*X := by
    by_contra! hneg
    have he : ∀ i : S, False := by
      intro i
      have hh := hsingle i
      have hp : 0 ≤ b*w i := mul_nonneg hrt.le (hw i).le
      linarith
    have hzero : X=0 := Finset.sum_eq_zero (fun i _ => (he i).elim)
    linarith
  have hsum : b*X ≤ (Fintype.card S:ℚ)*((r:ℚ)-(t:ℚ)*X) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset S))
      (f := fun i => b*w i) (g := fun _ => (r:ℚ)-(t:ℚ)*X)
      (fun i _ => by linarith [hsingle i])
    rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    exact hh
  have hbb : b*X ≤ n*((r:ℚ)-(t:ℚ)*X) :=
    hsum.trans (mul_le_mul_of_nonneg_right hSm hR)
  have hβ' : X ≤ (r:ℚ)*n/((t:ℚ)*n+b) := by
    apply (le_div_iff₀ (add_pos (mul_pos htQ hn) hrt)).2
    linarith [hbb]
  apply hge.trans
  simpa [X,hsum',n,b] using hβ'

end DotExplore.Packing

end
