module
public import SingleOrbit.SingleOrbitGroup
public import FractionalOrbit.OrbitObstruction

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.MultiOrbit
open AdaptiveWords DotExplore.Packing DotExplore.SingleOrbit
variable {K V I X : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V]

/-- Joint irreducibility of actual generators, expressed as an order condition
on every actual invariant subspace. -/
def irreducible (T : I→V→ₗ[K]V) : Prop :=
  ∀ H : Submodule K V,(∀ i,H.map (T i)≤H)→H=⊥ ∨ H=⊤

/-- A dimension product bound from the common actual finite word law,
with no finiteness of the generator family. This is useful for
cross-orbit incidence with a single fixed test space. -/
theorem irreducible_cross_bound (T : I→V→ₗ[K]V)
    (hinj : ∀ i,Function.Injective (T i)) (hirr : irreducible T)
    (W E : Submodule K V) (t : ℕ)
    (hcross : ∀ a : List I,t≤finrank K (W.map (word T a)⊓E : Submodule K V)) :
    finrank K V*t≤finrank K W*finrank K E := by
  classical
  let D:=finrank K V
  let r:=finrank K W
  let s:=finrank K E
  have htW : t≤r := by
    have h:=hcross []
    have he : W.map (word T [])=W := by simp [word]
    rw [he] at h
    exact h.trans (Submodule.finrank_mono inf_le_left)
  have htE : t≤s := by
    have h:=hcross []
    exact h.trans (Submodule.finrank_mono inf_le_right)
  by_cases hD : D≤1
  · by_cases ht : t=0
    · simp [ht]
    · have hr : 1≤r := by omega
      calc
        D*t≤1*t := Nat.mul_le_mul_right _ hD
        _≤r*s := Nat.mul_le_mul hr htE
  by_contra! hn
  let n:=D-1
  have hn0 : 0<n := by omega
  have hDn : n+1=D := by omega
  have hDpos : 0<(D:ℚ) := by exact_mod_cast (show 0<D by omega)
  have hrD : r≤n+1 := by rw [hDn]; exact Submodule.finrank_le W
  have hobs (A : Submodule K V) (hA : FiniteDimensional K A)
      (hd : finrank K A<n+1) (hi : ∀ i,A.map (T i)≤A) : W⊓A=⊥ := by
    rcases hirr A hi with he|he
    · rw [he,inf_bot_eq]
    · rw [he,finrank_top,hDn] at hd
      exact (lt_irrefl _ hd).elim
  have hlt : (r:ℚ)*(s:ℚ)/(D:ℚ)<(t:ℚ) := by
    apply (div_lt_iff₀ hDpos).mpr
    exact_mod_cast (show r*s<t*D by simpa [r,s,D,Nat.mul_comm] using hn)
  let ε:=((t:ℚ)-(r:ℚ)*(s:ℚ)/(D:ℚ))/2
  have hε : 0<ε := by unfold ε; linarith
  obtain ⟨cs,hcs⟩ := uniform_epsilon T hinj W n hn0 hrD hobs ε hε
  have hm:=hcs E inferInstance
  have hline : line r n s=(r:ℚ)*(s:ℚ)/(D:ℚ) := by
    unfold line
    have he : (n:ℚ)+1=(D:ℚ) := by exact_mod_cast hDn
    rw [he]
  have hmean : mean (coinSet cs.length) (coinWeight cs.length) T W (selected cs) E <(t:ℚ) := by
    change _≤line r n s+ε at hm
    rw [hline] at hm
    unfold ε at hm
    linarith
  obtain ⟨bs,hbs,hscore⟩ := exists_selected_low (coinSet cs.length) (coinWeight cs.length)
    (coinWeight_nonneg cs.length) (coinWeight_norm cs.length) T W E cs t hmean
  have hh:=hcross (selected cs bs)
  unfold score at hscore
  exact (not_lt_of_ge (by exact_mod_cast hh)) hscore

/-- Pairwise-intersecting orbit bound with cleared integer denominator. -/
theorem irreducible_pair_bound (T : I→V→ₗ[K]V)
    (hinj : ∀ i,Function.Injective (T i)) (hirr : irreducible T)
    (W : Submodule K V) (t : ℕ) (ht :0<t) (htr : t≤finrank K W)
    (hpair : ∀ a b : List I,t≤finrank K
      (W.map (word T a)⊓W.map (word T b) : Submodule K V)) :
    finrank K V*t≤finrank K W*(finrank K W-1)+t := by
  let r:=finrank K W
  obtain ⟨H,hH,hd,hInv,hnz⟩ := invariant_obstacle_t_intersecting T hinj W r t
    (by omega) ht htr rfl hpair
  have he : H=⊤ := by
    rcases hirr H hInv with h|h
    · rw [h,inf_bot_eq] at hnz
      exact (hnz rfl).elim
    · exact h
  rw [he,finrank_top] at hd
  calc
    finrank K V*t ≤ (r*(r-1)/t+1)*t := Nat.mul_le_mul_right _ hd
    _ = r*(r-1)/t*t+t := by rw [Nat.add_mul,one_mul]
    _ ≤ r*(r-1)+t := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem dual_irreducible (T : I→V→ₗ[K]V) (hirr : irreducible T) :
    irreducible (fun i=>(T i).dualMap) := by
  intro U hU
  have hA (i : I) : U.dualCoannihilator.map (T i)≤U.dualCoannihilator := by
    rintro _ ⟨v,hv,rfl⟩
    change v∈U.dualCoannihilator at hv
    rw [Submodule.mem_dualCoannihilator] at hv ⊢
    intro φ hφ
    exact hv _ (hU i (Submodule.mem_map.mpr ⟨φ,hφ,rfl⟩))
  have he : U.dualCoannihilator.dualAnnihilator=U :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rcases hirr U.dualCoannihilator hA with h|h
  · rw [h,Submodule.dualAnnihilator_bot] at he
    exact Or.inr he.symm
  · rw [h,Submodule.dualAnnihilator_top] at he
    exact Or.inl he.symm

/-- Dualizing an equivariant family reverses its permutation. -/
theorem dual_map_family (B : X→Submodule K V) (e : V≃ₗ[K]V) (p : Equiv.Perm X)
    (hm : ∀ i,(B i).map e.toLinearMap=B (p i)) (x : X) :
    (B x).dualAnnihilator.map e.toLinearMap.dualMap=(B (p.symm x)).dualAnnihilator := by
  have hcomap : (B x).comap e.toLinearMap=B (p.symm x) := by
    have hh:=hm (p.symm x)
    rw [p.apply_symm_apply] at hh
    rw [←hh,Submodule.comap_map_eq_of_injective e.injective]
  have hle := Submodule.dualAnnihilator_map_dualMap_le (B x) e.toLinearMap
  rw [hcomap] at hle
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hdim : finrank K (B x)=finrank K (B (p.symm x)) := by
    have hh:=hm (p.symm x)
    rw [p.apply_symm_apply] at hh
    rw [←hh]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
  rw [←(Submodule.equivMapOfInjective _ (LinearMap.dualMap_injective_of_surjective e.surjective) (B x).dualAnnihilator).finrank_eq]
  have h1:=Subspace.finrank_add_finrank_dualAnnihilator_eq (B x)
  have h2:=Subspace.finrank_add_finrank_dualAnnihilator_eq (B (p.symm x))
  omega

omit [FiniteDimensional K V] in
theorem word_family (U : X→Submodule K V) (T : I→V→ₗ[K]V)
    (hm : ∀ i x,∃ y,(U x).map (T i)=U y) (x : X) (a : List I) :
    ∃ y,(U x).map (word T a)=U y := by
  induction a with
  | nil => exact ⟨x,by simp [word]⟩
  | cons i a ih =>
    obtain ⟨y,hy⟩:=ih
    obtain ⟨z,hz⟩:=hm i y
    refine ⟨z,?_⟩
    simp only [word,Submodule.map_comp,hy,hz]

/-- The dual-intersection bound comes from the original ordered distance,
with the first rank on the same side as the original second argument. -/
theorem dual_cross (A B : Submodule K V) (k : ℕ) (h : dist B A≤k) :
    finrank K A.dualAnnihilator-k≤finrank K (A.dualAnnihilator⊓B.dualAnnihilator :
      Submodule K (Module.Dual K V)) := by
  have hA:=Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have hAB:=Subspace.finrank_add_finrank_dualAnnihilator_eq (A⊔B)
  have hm:=Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [Submodule.dualAnnihilator_sup_eq] at hAB
  unfold dist at h
  rw [inf_comm B A] at h
  omega

/-- Arithmetic package: if a large dual rank a>k supplies both the
pairwise and the cross-orbit packing inequalities, every primal
rank b is at most k². Includes the equality-rank rigidity. -/
theorem dimension_arithmetic (D a b k : ℕ) (hak : k<a)
    (hpair : D*(a-k)≤a*(a-1)+(a-k))
    (hcross : D*(a-k)≤a*(D-b)) (hbD : b≤D) :
    b≤k^2 ∧ (2≤k→b=k^2→a=k+1 ∧ (D=k^2+k ∨ D=k^2+k+1)) := by
  let t:=a-k
  have ht : 0<t := by omega
  have hat : a=k+t := by omega
  have hcross' : D*t≤a*(D-b) := hcross
  have hsum : D*t+a*b≤a*D := by
    have he : a*(D-b)+a*b=a*D := by rw [←Nat.mul_add,Nat.sub_add_cancel hbD]
    omega
  have hprod : a*b≤k*D := by
    have he : a*D=k*D+t*D := by rw [hat,Nat.add_mul]
    rw [Nat.mul_comm D t] at hsum
    omega
  have hzero : k=0→b=0 := by
    intro hk
    rw [hk,zero_mul] at hprod
    rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hprod) with h|h
    · omega
    · exact h
  by_cases hk : k=0
  · have hz:=hzero hk
    simp [hk,hz]
  have hk1 : 1≤k := by omega
  have h1 : a-1≤k*t := by
    have hmul : (k-1)*(t-1)+k+t=k*t+1 := by
      have hK : k-1+1=k := Nat.sub_add_cancel hk1
      have hT : t-1+1=t := Nat.sub_add_cancel ht
      nlinarith
    omega
  have hD : D≤a*k+1 := by
    apply Nat.le_of_mul_le_mul_right (c:=t) _ ht
    calc
      D*t≤a*(a-1)+t := hpair
      _≤a*(k*t)+t := Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
      _=(a*k+1)*t := by ring
  have hab : b≤k^2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left a (show k^2+1≤b by omega)
    have hD' := Nat.mul_le_mul_left k hD
    nlinarith
  refine ⟨hab,?_⟩
  intro hk2 hb
  have hdlo : a*k≤D := by
    apply Nat.le_of_mul_le_mul_left (c:=k) _ (by omega)
    rw [hb] at hprod
    nlinarith
  have ht1 : t=1 := by
    by_contra! hn
    have ht2 : 2≤t := by omega
    have hD' := Nat.mul_le_mul_right t hdlo
    have hgap : k*t≥(a-1)+1 := by
      have hmul : (k-1)*(t-1)+k+t=k*t+1 := by
        have hK : k-1+1=k := Nat.sub_add_cancel hk1
        have hT : t-1+1=t := Nat.sub_add_cancel ht
        nlinarith
      have hm : 1≤(k-1)*(t-1) := Nat.mul_pos (by omega) (by omega)
      omega
    have hmul:=Nat.mul_le_mul_left a hgap
    have hh : a*k*t≤a*(a-1)+t := hD'.trans hpair
    nlinarith
  have ha1 : a=k+1 := by omega
  rw [ha1] at hD hdlo
  constructor
  · exact ha1
  · have hL : k^2+k≤D := by nlinarith
    have hU : D≤k^2+k+1 := by nlinarith
    omega

/-- Mixed-rank, arbitrarily many orbits in a finite-dimensional irreducible
representation. A single high codimension forces every original rank ≤k². -/
theorem irreducible_mixed_rank_bound (B : X→Submodule K V)
    (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (hirr : irreducible (fun i=>(T i).toLinearMap))
    (k : ℕ) (hpair : ∀ x y,dist (B x) (B y)≤k)
    (x y : X) (hax : k<finrank K (B x).dualAnnihilator) :
    finrank K (B y)≤k^2 ∧
      (2≤k→finrank K (B y)=k^2→finrank K (B x).dualAnnihilator=k+1 ∧
        (finrank K V=k^2+k ∨ finrank K V=k^2+k+1)) := by
  let U (x : X):=(B x).dualAnnihilator
  let T' (i : I):=(T i).toLinearMap.dualMap
  have hT' : ∀ i,Function.Injective (T' i) := fun i=>LinearMap.dualMap_injective_of_surjective (T i).surjective
  have hI' : irreducible T' := dual_irreducible _ hirr
  have hm' (i : I) (x : X) : ∃ y,(U x).map (T' i)=U y :=
    ⟨(π i).symm x,dual_map_family B (T i) (π i) (hm i) x⟩
  let a:=finrank K (U x)
  let t:=a-k
  have hat : k<a := hax
  have ht : 0<t := by omega
  have hta : t≤a := Nat.sub_le _ _
  have hw (l : List I) : ∃ z,(U x).map (word T' l)=U z :=
    word_family U T' hm' x l
  have hdim (l : List I) : finrank K ((U x).map (word T' l))=a :=
    (Submodule.equivMapOfInjective _ (word_injective T' hT' l) _).finrank_eq.symm
  have hcross (l : List I) : t≤finrank K ((U x).map (word T' l)⊓U y :
      Submodule K (Module.Dual K V)) := by
    obtain ⟨z,hz⟩:=hw l
    have hd:=hdim l
    rw [hz] at hd ⊢
    have hh:=dual_cross (B z) (B y) k (hpair y z)
    change finrank K (U z)-k≤_ at hh
    rw [hd] at hh
    exact hh
  have hpair' (l m : List I) : t≤finrank K ((U x).map (word T' l)⊓(U x).map (word T' m) :
      Submodule K (Module.Dual K V)) := by
    obtain ⟨z,hz⟩:=hw l
    obtain ⟨w,hw'⟩:=hw m
    have hd:=hdim l
    rw [hz] at hd ⊢
    rw [hw']
    have hh:=dual_cross (B z) (B w) k (hpair w z)
    change finrank K (U z)-k≤_ at hh
    rw [hd] at hh
    exact hh
  have hc:=irreducible_cross_bound T' hT' hI' (U x) (U y) t hcross
  have hp:=irreducible_pair_bound T' hT' hI' (U x) t ht hta hpair'
  rw [Subspace.dual_finrank_eq] at hc hp
  have hsum:=Subspace.finrank_add_finrank_dualAnnihilator_eq (B y)
  have he : finrank K (U y)=finrank K V-finrank K (B y) := by change finrank K (B y).dualAnnihilator=_; omega
  rw [he] at hc
  exact dimension_arithmetic (finrank K V) a (finrank K (B y)) k hax hp hc (Submodule.finrank_le _)

/-- Full primal conclusion for arbitrary mixed-rank families of subspaces
in finite-dimensional irreducible representations. In fact H=0 or V. -/
theorem irreducible_multi_orbit_quadratic (B : X→Submodule K V)
    (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (hirr : irreducible (fun i=>(T i).toLinearMap))
    (k : ℕ) (hpair : ∀ x y,dist (B x) (B y)≤k) :
    ∃ H : Submodule K V,(H=⊥ ∨ H=⊤) ∧ (∀ i,H.map (T i).toLinearMap=H) ∧
      ∀ x,dist H (B x)≤k ∧ dist (B x) H≤k^2 := by
  classical
  by_cases hex : ∃ x,k<finrank K (B x).dualAnnihilator
  · obtain ⟨x,hx⟩:=hex
    refine ⟨⊥,Or.inl rfl,fun i=>by simp,fun y=>?_⟩
    have hh:=(irreducible_mixed_rank_bound B T π hm hirr k hpair x y hx).1
    unfold dist
    rw [bot_inf_eq,inf_bot_eq,finrank_bot]
    simp [hh]
  · push Not at hex
    refine ⟨⊤,Or.inr rfl,fun i=>by rw [Submodule.map_top,LinearMap.range_eq_top.mpr (T i).surjective],fun y=>?_⟩
    have hdim:=Subspace.finrank_add_finrank_dualAnnihilator_eq (B y)
    have h:=hex y
    unfold dist
    rw [top_inf_eq,inf_top_eq,finrank_top]
    omega

end DotExplore.MultiOrbit

end
