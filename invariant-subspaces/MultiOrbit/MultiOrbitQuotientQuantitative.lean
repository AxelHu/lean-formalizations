module
public import MultiOrbit.MultiOrbitCriticalQuotient

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.MultiOrbit
open AdaptiveWords DotExplore.Packing DotExplore.SingleOrbit
variable {K V I X : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A true common word with the sum of two intersections at most the
uniform dimension-product expectation, with denominator cleared.
This simultaneously controls the two actual tests, not their separate
extrema. -/
theorem irreducible_common_sum [FiniteDimensional K V]
    (T : I→V→ₗ[K]V) (hinj : ∀ i,Function.Injective (T i)) (hirr : irreducible T)
    (W A B : Submodule K V) (hD : 1<finrank K V) (hr : 0<finrank K W) :
    ∃ w : List I,finrank K V*
      (finrank K (W.map (word T w)⊓A : Submodule K V)+finrank K (W.map (word T w)⊓B : Submodule K V))≤
      finrank K W*(finrank K A+finrank K B) := by
  classical
  let D:=finrank K V
  let r:=finrank K W
  let s:=finrank K A+finrank K B
  let a:ℚ:=(D:ℚ)*(s:ℚ)/((r:ℚ)*(s:ℚ)+1)
  let b:ℚ:=(D:ℚ)/r
  have hrQ : 0<(r:ℚ) := by exact_mod_cast hr
  have hDQ : 0<(D:ℚ) := by exact_mod_cast (show 0<D by omega)
  have ha : 0≤a := by unfold a; positivity
  have hab : a<b := by
    unfold a b
    apply (div_lt_div_iff₀ (by positivity) hrQ).mpr
    nlinarith
  let M:=(a+b)/2
  have hM : 0<M := by unfold M; linarith
  have hM1 : a<M := by unfold M; linarith
  have hM2 : M<b := by unfold M; linarith
  have hMlt : M*(finrank K W:ℚ)<(finrank K V:ℚ) := (lt_div_iff₀ hrQ).mp hM2
  obtain ⟨cs,x,hx,hf,hxsum⟩:=irreducible_word_packing_mass T hinj hirr W hD hr M hM hMlt
  let U : ↥(coinSet cs.length)→Submodule K V := fun i=>W.map (word T (selected cs i.val))
  by_contra! hn
  have hrank (i : ↥(coinSet cs.length)) : r*s+1≤D*(finrank K (U i⊓A : Submodule K V)+
      finrank K (U i⊓B : Submodule K V)) := by
    have hh := hn (selected cs i.val)
    change r*s<D*(finrank K (U i⊓A : Submodule K V)+finrank K (U i⊓B : Submodule K V)) at hh
    omega
  have hsum :
      (∑ i,x i*((r:ℚ)*(s:ℚ)+1))≤
      (∑ i,x i*((D:ℚ)*((finrank K (U i⊓A : Submodule K V):ℚ)+
        (finrank K (U i⊓B : Submodule K V):ℚ)))) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hx i)
    exact_mod_cast hrank i
  rw [←Finset.sum_mul,hxsum] at hsum
  have hfa:=hf A
  have hfb:=hf B
  unfold rowValue profile at hfa hfb
  have hfa' : ∑ i,x i*(finrank K (U i⊓A : Submodule K V):ℚ)≤finrank K A := hfa
  have hfb' : ∑ i,x i*(finrank K (U i⊓B : Submodule K V):ℚ)≤finrank K B := hfb
  have he :
      (∑ i,x i*((D:ℚ)*((finrank K (U i⊓A : Submodule K V):ℚ)+
        (finrank K (U i⊓B : Submodule K V):ℚ))))=
      (D:ℚ)*((∑ i,x i*(finrank K (U i⊓A : Submodule K V):ℚ))+
        (∑ i,x i*(finrank K (U i⊓B : Submodule K V):ℚ))) := by
    conv_rhs => rw [mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hsum
  have hle := mul_le_mul_of_nonneg_left (add_le_add hfa' hfb') hDQ.le
  have hstrict : (D:ℚ)*s<M*((r:ℚ)*s+1) := by
    unfold a at hM1
    exact (div_lt_iff₀ (show 0<(r:ℚ)*s+1 by positivity)).mp hM1
  unfold s at hstrict hsum
  push_cast at hstrict hsum
  linarith

/-- Quantitative actual kernel distance after splitting off a finite
irreducible quotient. A common word is used for the two quotient
distances, so no independent factor maxima are ever added. -/
theorem quotient_kernel_quantitative
    (B : X→Submodule K V) (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (K0 : Submodule K V) [FiniteDimensional K (V⧸K0)]
    (hK : ∀ i,K0.map (T i).toLinearMap=K0)
    (hirr : irreducible (fun i=>(quotientEquiv K0 (T i) (hK i)).toLinearMap))
    (k : ℕ) (hf : ∀ x y,relFinite (B x) (B y))
    (hd : ∀ x y,relDist (B x) (B y)≤k)
    (x0 : X) (r : ℕ) (hr : 0<r)
    (hr0 : finrank K ((B x0).map K0.mkQ).dualAnnihilator=r)
    (hD : 1<finrank K (V⧸K0)) (x y : X) :
    let D:=finrank K (V⧸K0)
    let a:=finrank K ((B x).map K0.mkQ).dualAnnihilator
    let b:=finrank K ((B y).map K0.mkQ).dualAnnihilator
    D*(relDist (B x⊓K0) (B y⊓K0)+r+b)≤2*k*D+r*(a+b) := by
  classical
  dsimp only
  let D:=finrank K (V⧸K0)
  let P (x : X):=(B x).map K0.mkQ
  let E (i : I):=quotientEquiv K0 (T i) (hK i)
  have hmP (i : I) (x : X) : (P x).map (E i).toLinearMap=P (π i x) := by
    unfold P E
    rw [←Submodule.map_comp,quotientEquiv_mkQ,Submodule.map_comp,hm i x]
  let U (x : X):=(P x).dualAnnihilator
  let T' (i : I):=(E i).toLinearMap.dualMap
  have hT' : ∀ i,Function.Injective (T' i) := fun i=>LinearMap.dualMap_injective_of_surjective (E i).surjective
  have hI' : irreducible T' := dual_irreducible _ hirr
  have hm' (i : I) (x : X) : ∃ y,(U x).map (T' i)=U y :=
    ⟨(π i).symm x,dual_map_family P (E i) (π i) (hmP i) x⟩
  have hD' : 1<finrank K (Module.Dual K (V⧸K0)) := by rw [Subspace.dual_finrank_eq]; exact hD
  obtain ⟨w,hw⟩:=irreducible_common_sum T' hT' hI' (U x0) (U x) (U y) hD' (by rw [hr0]; exact hr)
  obtain ⟨z,hz⟩:=word_family U T' hm' x0 w
  have hdim := (Submodule.equivMapOfInjective _ (word_injective T' hT' w) (U x0)).finrank_eq.symm
  rw [hz] at hdim hw
  rw [Subspace.dual_finrank_eq] at hw
  have hrU0 : finrank K (U x0)=r := hr0
  rw [hrU0] at hdim hw
  change D*(finrank K (U z⊓U x : Submodule K (Module.Dual K (V⧸K0)))+
    finrank K (U z⊓U y : Submodule K (Module.Dual K (V⧸K0))))≤
      r*(finrank K (U x)+finrank K (U y)) at hw
  let a:=finrank K (U x)
  let b:=finrank K (U y)
  let ix:=finrank K (U z⊓U x : Submodule K (Module.Dual K (V⧸K0)))
  let iy:=finrank K (U z⊓U y : Submodule K (Module.Dual K (V⧸K0)))
  have hix : ix≤r := by unfold ix; rw [←hdim]; exact Submodule.finrank_mono inf_le_left
  have hiy : iy≤b := Submodule.finrank_mono inf_le_right
  have h1:=quotient_kernel_distance_budget (B x) (B z) K0 (hf x z)
  have h2:=quotient_kernel_distance_budget (B z) (B y) K0 (hf z y)
  change relDist (B x⊓K0) (B z⊓K0)+relDist (P x) (P z)≤_ at h1
  change relDist (B z⊓K0) (B y⊓K0)+relDist (P z) (P y)≤_ at h2
  rw [relDist_eq_dist (P x) (P z),finite_dual_distance_exact] at h1
  rw [relDist_eq_dist (P z) (P y),finite_dual_distance_exact] at h2
  change relDist (B x⊓K0) (B z⊓K0)+(finrank K (U z)-finrank K (U x⊓U z : Submodule K (Module.Dual K (V⧸K0))))≤_ at h1
  change relDist (B z⊓K0) (B y⊓K0)+(b-iy)≤_ at h2
  rw [inf_comm (U x) (U z),hdim] at h1
  change relDist (B x⊓K0) (B z⊓K0)+(r-ix)≤_ at h1
  have ht := (relFinite_triangle (kernel_distance_finite (B x) (B z) K0 (hf x z))
    (kernel_distance_finite (B z) (B y) K0 (hf z y))).2
  have hd1:=hd x z
  have hd2:=hd z y
  have hsum : relDist (B x⊓K0) (B y⊓K0)+r+b≤2*k+ix+iy := by omega
  change D*(relDist (B x⊓K0) (B y⊓K0)+r+b)≤2*k*D+r*(a+b)
  have hm:=Nat.mul_le_mul_left D hsum
  change D*(ix+iy)≤r*(a+b) at hw
  nlinarith

/-- Uniform kernel-budget bound using a specified minimum and maximum
dual rank in the irreducible quotient. -/
theorem quotient_kernel_uniform_budget
    (B : X→Submodule K V) (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (K0 : Submodule K V) [FiniteDimensional K (V⧸K0)]
    (hK : ∀ i,K0.map (T i).toLinearMap=K0)
    (hirr : irreducible (fun i=>(quotientEquiv K0 (T i) (hK i)).toLinearMap))
    (k : ℕ) (hf : ∀ x y,relFinite (B x) (B y))
    (hd : ∀ x y,relDist (B x) (B y)≤k)
    (x0 : X) (r s : ℕ) (hr : 0<r)
    (hr0 : finrank K ((B x0).map K0.mkQ).dualAnnihilator=r)
    (hrmax : ∀ x,finrank K ((B x).map K0.mkQ).dualAnnihilator≤r)
    (hsmin : ∀ x,s≤finrank K ((B x).map K0.mkQ).dualAnnihilator)
    (hD : 1<finrank K (V⧸K0)) (x y : X) :
    let D:=finrank K (V⧸K0)
    D*relDist (B x⊓K0) (B y⊓K0)+(D-r)*(r+s)≤2*k*D := by
  dsimp only
  let D:=finrank K (V⧸K0)
  let a:=finrank K ((B x).map K0.mkQ).dualAnnihilator
  let b:=finrank K ((B y).map K0.mkQ).dualAnnihilator
  have h1 := quotient_kernel_quantitative B T π hm K0 hK hirr k hf hd x0 r hr hr0 hD x y
  dsimp only at h1
  change D*(relDist (B x⊓K0) (B y⊓K0)+r+b)≤2*k*D+r*(a+b) at h1
  have ha : a≤r:=hrmax x
  have hb : s≤b:=hsmin y
  have hrD : r≤D := by
    unfold D
    rw [←hr0,←Subspace.dual_finrank_eq (K:=K) (V:=V⧸K0)]
    exact Submodule.finrank_le _
  have hm1:=Nat.mul_le_mul_left r (show a+b≤r+b by omega)
  have hm2:=Nat.mul_le_mul_left (D-r) (show r+s≤r+b by omega)
  have he : D-r+r=D:=Nat.sub_add_cancel hrD
  change D*relDist (B x⊓K0) (B y⊓K0)+(D-r)*(r+s)≤2*k*D
  nlinarith

end DotExplore.MultiOrbit

end
