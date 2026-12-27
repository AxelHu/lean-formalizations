module
public import SingleOrbit.SingleOrbitNearAbstract

@[expose] public section

open scoped BigOperators
namespace DotExplore.SingleOrbit

/-- A finitely supported probability law, represented by a finite
list of points. Repeated entries are allowed. -/
structure FinLaw (X : Type*) where
  n : ℕ
  point : Fin n→X
  weight : Fin n→ℝ
  nonneg : ∀ i,0≤weight i
  norm : ∑ i,weight i=1

namespace FinLaw
variable {X : Type*}

def single (x : X) : FinLaw X := ⟨1,fun _=>x,fun _=>1,by simp,by simp⟩
instance [Nonempty X] : Nonempty (FinLaw X) := ⟨single (Classical.choice inferInstance)⟩

noncomputable def mean (μ : FinLaw X) (f : X→ℝ) : ℝ := ∑ i,μ.weight i*f (μ.point i)

noncomputable def mix (μ : FinLaw X) (p : Equiv.Perm X) : FinLaw X where
  n:=μ.n+μ.n
  point:=Fin.addCases μ.point (p ∘ μ.point)
  weight:=Fin.addCases (fun i=>μ.weight i/2) (fun i=>μ.weight i/2)
  nonneg:=by
    intro i
    refine Fin.addCases (m:=μ.n) (n:=μ.n) (fun j=>?_) (fun j=>?_) i
    · rw [Fin.addCases_left]
      exact div_nonneg (μ.nonneg j) (by norm_num)
    · rw [Fin.addCases_right]
      exact div_nonneg (μ.nonneg j) (by norm_num)
  norm:=by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right]
    simp only [←Finset.sum_div,μ.norm]
    norm_num

theorem mean_mix (μ : FinLaw X) (p : Equiv.Perm X) (f : X→ℝ) :
    (μ.mix p).mean f=(μ.mean f+μ.mean (f ∘ p))/2 := by
  unfold mean mix
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
  rw [show (∑ i,μ.weight i/2*f (μ.point i))=(∑ i,μ.weight i*f (μ.point i))/2 by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring,
    show (∑ i,μ.weight i/2*f (p (μ.point i)))=(∑ i,μ.weight i*f (p (μ.point i)))/2 by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring]
  ring

theorem mean_le_mean (μ : FinLaw X) (f g : X→ℝ) (h : ∀ x,f x≤g x) :
    μ.mean f≤μ.mean g := by
  unfold mean
  exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h _) (μ.nonneg i))

theorem mean_const (μ : FinLaw X) (c : ℝ) : μ.mean (fun _=>c)=c := by
  unfold mean
  rw [←Finset.sum_mul,μ.norm,one_mul]

theorem mean_add (μ : FinLaw X) (f g : X→ℝ) :
    μ.mean (fun x=>f x+g x)=μ.mean f+μ.mean g := by
  unfold mean
  simp_rw [mul_add,Finset.sum_add_distrib]

theorem mean_sub (μ : FinLaw X) (f g : X→ℝ) :
    μ.mean (fun x=>f x-g x)=μ.mean f-μ.mean g := by
  unfold mean
  simp_rw [mul_sub,Finset.sum_sub_distrib]

theorem mean_mul (μ : FinLaw X) (c : ℝ) (f : X→ℝ) :
    μ.mean (fun x=>c*f x)=c*μ.mean f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end FinLaw
end DotExplore.SingleOrbit

end
