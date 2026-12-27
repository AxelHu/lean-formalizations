module
public import SingleOrbit.SingleOrbitCertificate

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.SingleOrbit
open DotExplore.Packing
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V] [Fintype I]

omit [Fintype I] in
theorem annihilator_ranks (B : I→Submodule K V) (H : Submodule K V) (a k : ℕ)
    (ha : ∀ i,dist H (B i)=a) (hpair : ∀ i j,dist (B i) (B j)≤k) :
    let U : I→Submodule K (Module.Dual K H) := fun i=>((B i).comap H.subtype).dualAnnihilator
    (∀ i,finrank K (U i)=a) ∧
    (∀ i j,a-k≤finrank K (U i⊓U j : Submodule K (Module.Dual K H))) := by
  classical
  dsimp only
  let C : I→Submodule K H := fun i=>(B i).comap H.subtype
  let U : I→Submodule K (Module.Dual K H) := fun i=>(C i).dualAnnihilator
  have hC (i : I) : finrank K (C i)+a=finrank K H := by
    have hh := ha i
    unfold dist at hh
    rw [comap_rank_inf]
    have hle := Submodule.finrank_mono (inf_le_left : H⊓B i≤H)
    omega
  have hr (i : I) : finrank K (U i)=a := by
    have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq (C i)
    change finrank K (C i)+finrank K (U i)=finrank K H at hh
    have hd := hC i
    omega
  refine ⟨hr,?_⟩
  intro i j
  have hl := cut_rank_loss (B j) (B i) H
  have hle := hl.trans (hpair j i)
  have hcomap : C j⊓C i=(B j⊓B i).comap H.subtype := by
    unfold C
    rw [Submodule.comap_inf]
  have hcap : finrank K (C j)-finrank K (C j⊓C i : Submodule K H)≤k := by
    unfold C at hcomap ⊢
    rw [hcomap,comap_rank_inf,comap_rank_inf]
    rw [show H⊓B j=B j⊓H by ac_rfl,show H⊓(B j⊓B i)=(B j⊓H)⊓B i by ac_rfl]
    exact hle
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (C i) (C j)
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq (C i⊔C j)
  rw [Submodule.dualAnnihilator_sup_eq] at hdim
  change finrank K (C i⊔C j : Submodule K H)+finrank K (U i⊓U j : Submodule K (Module.Dual K H))=finrank K H at hdim
  have hci := hC i
  have hcj := hC j
  rw [inf_comm] at hsum
  change a-k≤finrank K (U i⊓U j : Submodule K (Module.Dual K H))
  have hcap' : finrank K (C j)≤finrank K (C j⊓C i : Submodule K H)+k := by omega
  omega

theorem factor_monotone_bound (a k : ℕ) (hk : 1≤k) (ha : k+1≤a) :
    ((a:ℝ)-1)/((a-k:ℕ):ℝ)+1/(a:ℝ)≤(k:ℝ)+1/((k:ℝ)+1) := by
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have haR : (k:ℝ)+1≤a := by exact_mod_cast ha
  rw [Nat.cast_sub (by omega : k≤a)]
  have ht : 0<(a:ℝ)-(k:ℝ) := by linarith
  have hr : 0<(a:ℝ) := by linarith
  have h1 : ((a:ℝ)-1)/((a:ℝ)-(k:ℝ))=1+((k:ℝ)-1)/((a:ℝ)-(k:ℝ)) := by field_simp; ring
  rw [h1]
  have h2 : ((k:ℝ)-1)/((a:ℝ)-(k:ℝ))≤(k:ℝ)-1 := by
    apply (div_le_iff₀ ht).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hkR) (show 0≤(a:ℝ)-(k:ℝ)-1 by linarith)]
  have h3 : 1/(a:ℝ)≤1/((k:ℝ)+1) := by
    apply (div_le_div_iff₀ hr (by positivity)).2
    linarith
  linarith

theorem near_inside_bound (B : I→Submodule K V) (p : I→ℝ) (l ε : ℝ)
    (hp : ∀ i,0≤p i) (hnorm : ∑ i,p i=1) (hl : 0<l) (hε : 0≤ε)
    (H : Submodule K V) (a k : ℕ) (hk : 1≤k)
    (ha : ∀ i,dist H (B i)=a) (hpair : ∀ i j,dist (B i) (B j)≤k)
    (hnear : ∀ S : Submodule K V,loss B p l H≤loss B p l S+ε)
    (hu : l+ε<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)) : a≤k := by
  classical
  by_contra! hbad
  let U : I→Submodule K (Module.Dual K H) := fun i=>((B i).comap H.subtype).dualAnnihilator
  let x : I→ℝ := fun i=>p i/(l+ε)
  have hlε : 0<l+ε := by linarith
  obtain ⟨hrU,hinter⟩ := annihilator_ranks B H a k ha hpair
  have hf := dual_feasible_near B p l ε hp hnorm hl hε H hnear
  have hh := fractional_intersecting_real U a (a-k) (by omega) (by omega) hrU hinter x
    (fun i=>div_nonneg (hp i) hlε.le) (fun J _=>hf J)
  have hsum : ∑ i,x i=1/(l+ε) := by unfold x; rw [← Finset.sum_div,hnorm]
  rw [hsum] at hh
  have hfac := factor_monotone_bound a k hk (by omega)
  have hcon := hh.trans hfac
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hkpos : 0< (k:ℝ)+1 := by positivity
  have hden : 0<(k:ℝ)^2+(k:ℝ)+1 := by positivity
  have hmul := (lt_div_iff₀ hden).mp hu
  have hcontr : 1/(l+ε)>(k:ℝ)+1/((k:ℝ)+1) := by
    apply (lt_div_iff₀ hlε).2
    have he : ((k:ℝ)+1/((k:ℝ)+1))=( (k:ℝ)^2+k+1)/((k:ℝ)+1) := by field_simp
    rw [he,div_mul_eq_mul_div]
    apply (div_lt_iff₀ hkpos).2
    nlinarith only [hmul]
  exact (not_lt_of_ge hcon) hcontr

/-- Finite ambient certificate, no group action assumed: the invariance
and orbit transitivity enter exactly through the constant directed rank a. -/
theorem near_single_orbit_bounds (B : I→Submodule K V) (p : I→ℝ) (l ε : ℝ)
    (hp : ∀ i,0≤p i) (hnorm : ∑ i,p i=1) (hlpos : 0<l) (hε : 0≤ε)
    (H A : Submodule K V) (a k : ℕ) (hk : 1≤k)
    (ha : ∀ i,dist H (B i)=a) (hA : dist H A=a)
    (hpair : ∀ i j,dist (B i) (B j)≤k) (hpairA : ∀ i,dist A (B i)≤k)
    (hnear : ∀ S : Submodule K V,loss B p l H≤loss B p l S+ε)
    (hl : (k:ℝ)+ε<l*((k:ℝ)^2+1))
    (hu : l+ε<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)) :
    dist H A≤k ∧ dist A H≤k^2 := by
  constructor
  · rw [hA]
    exact near_inside_bound B p l ε hp hnorm hlpos hε H a k hk ha hpair hnear hu
  · have hh := near_outside_bound B p l ε hp hnorm H A k hpairA hnear
    by_contra! hn
    have hb : (k:ℝ)^2+1≤dist A H := by exact_mod_cast (show k^2+1≤dist A H by omega)
    have hm := mul_le_mul_of_nonneg_left hb hlpos.le
    linarith

end DotExplore.SingleOrbit

end
