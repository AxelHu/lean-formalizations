module
public import MultiOrbit.MultiOrbitDistinguished
public import MultiOrbit.MultiOrbitAugmentPacking

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.MultiOrbit
open AdaptiveWords DotExplore.Packing DotExplore.SingleOrbit
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- A high-mass feasible packing produces a common saturated sample for
two tests. This is exact actual-subspace dimension, not a graded support
or pairwise graph approximation. -/
theorem packing_common_saturation [Fintype J] (U : J→Submodule K V) (x : J→ℚ)
    (hx : ∀ i,0≤x i) (hf : feasible U x)
    (A B : Submodule K V) (r t : ℕ)
    (hrA : finrank K A≤r) (hrB : finrank K B≤r)
    (hA : ∀ i,t≤finrank K (U i⊓A : Submodule K V))
    (hB : ∀ i,t≤finrank K (U i⊓B : Submodule K V))
    (hmass : 2*(r:ℚ)<(2*(t:ℚ)+1)*(∑ i,x i)) :
    ∃ i,finrank K (U i⊓A : Submodule K V)=t ∧
      finrank K (U i⊓B : Submodule K V)=t := by
  classical
  by_contra! hn
  have hrow (i : J) : 2*t+1≤finrank K (U i⊓A : Submodule K V)+
      finrank K (U i⊓B : Submodule K V) := by
    have h1:=hA i
    have h2:=hB i
    have h3:=hn i
    omega
  have hs :
      (∑ i,x i*(2*(t:ℚ)+1))≤
      (∑ i,x i*((finrank K (U i⊓A : Submodule K V):ℚ)+
        (finrank K (U i⊓B : Submodule K V):ℚ))) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hx i)
    exact_mod_cast hrow i
  rw [←Finset.sum_mul] at hs
  simp_rw [mul_add,Finset.sum_add_distrib] at hs
  have hfa:=hf A
  have hfb:=hf B
  unfold rowValue profile at hfa hfb
  have h1 : (finrank K A:ℚ)≤r := by exact_mod_cast hrA
  have h2 : (finrank K B:ℚ)≤r := by exact_mod_cast hrB
  nlinarith

/-- An irreducible actual word family with adequate ambient-to-rank
ratio has a simultaneous exact t-intersection witness for any two
lower-or-equal-rank tests meeting every word image in at least t. -/
theorem irreducible_common_saturation (T : I→V→ₗ[K]V)
    (hinj : ∀ i,Function.Injective (T i)) (hirr : irreducible T)
    (W A B : Submodule K V) (r t : ℕ) (hr : 0<r)
    (hrW : finrank K W=r) (hrA : finrank K A≤r) (hrB : finrank K B≤r)
    (hD : 1<finrank K V)
    (hthreshold : 2*r^2<finrank K V*(2*t+1))
    (hA : ∀ l : List I,t≤finrank K (W.map (word T l)⊓A : Submodule K V))
    (hB : ∀ l : List I,t≤finrank K (W.map (word T l)⊓B : Submodule K V)) :
    ∃ l : List I,finrank K (W.map (word T l)⊓A : Submodule K V)=t ∧
      finrank K (W.map (word T l)⊓B : Submodule K V)=t := by
  classical
  let a : ℚ := 2*(r:ℚ)/(2*(t:ℚ)+1)
  let b : ℚ := (finrank K V:ℚ)/r
  have hrQ : 0<(r:ℚ) := by exact_mod_cast hr
  have ha : 0<a := by unfold a; positivity
  have hlt : a<b := by
    unfold a b
    apply (div_lt_div_iff₀ (by positivity) hrQ).mpr
    have hh : 2*(r:ℚ)^2<(finrank K V:ℚ)*(2*(t:ℚ)+1) := by exact_mod_cast hthreshold
    nlinarith
  let M:=(a+b)/2
  have hM : 0<M := by unfold M; linarith
  have hm1 : a<M := by unfold M; linarith
  have hm2 : M<b := by unfold M; linarith
  have hMlt : M*(finrank K W:ℚ)<(finrank K V:ℚ) := by
    rw [hrW]
    exact (lt_div_iff₀ hrQ).mp hm2
  obtain ⟨cs,x,hx,hf,hmass⟩:=irreducible_word_packing_mass T hinj hirr W hD (by omega)
    M hM hMlt
  let U : ↥(coinSet cs.length)→Submodule K V := fun i=>W.map (word T (selected cs i.val))
  have hm : 2*(r:ℚ)<(2*(t:ℚ)+1)*(∑ i,x i) := by
    rw [hmass]
    unfold a at hm1
    have hh := (div_lt_iff₀ (show 0<2*(t:ℚ)+1 by positivity)).mp hm1
    nlinarith
  obtain ⟨i,hi⟩:=packing_common_saturation U x hx hf A B r t hrA hrB
    (fun i=>hA (selected cs i.val)) (fun i=>hB (selected cs i.val)) hm
  exact ⟨selected cs i.val,hi⟩

/-- The dual complement converts ordered quotient distance exactly,
with the codimension of the second original argument on the right. -/
theorem finite_dual_distance_exact (A B : Submodule K V) :
    dist A B=finrank K B.dualAnnihilator-finrank K
      (A.dualAnnihilator⊓B.dualAnnihilator : Submodule K (Module.Dual K V)) := by
  have hB:=Subspace.finrank_add_finrank_dualAnnihilator_eq B
  have hAB:=Subspace.finrank_add_finrank_dualAnnihilator_eq (A⊔B)
  rw [Submodule.dualAnnihilator_sup_eq] at hAB
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq A B
  unfold dist
  omega

end DotExplore.MultiOrbit

end
