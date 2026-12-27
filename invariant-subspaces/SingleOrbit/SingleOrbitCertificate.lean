module
public import FractionalOrbit.RealIntersection
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.SingleOrbit
open DotExplore.Packing
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V] [Fintype I]

omit [Fintype I] in
noncomputable def dist (A B : Submodule K V) : ℕ := finrank K A-finrank K (A⊓B : Submodule K V)

noncomputable def loss (B : I→Submodule K V) (p : I→ℝ) (l : ℝ) (S : Submodule K V) : ℝ :=
  ∑ i,p i*(l*(dist (B i) S:ℝ)+(1-l)*(dist S (B i):ℝ))

omit [Fintype I] in
theorem dist_cast (A B : Submodule K V) :
    (dist A B:ℝ)=(finrank K A:ℝ)-finrank K (A⊓B : Submodule K V) := by
  unfold dist
  rw [Nat.cast_sub (Submodule.finrank_mono inf_le_left)]

theorem loss_expand (B : I→Submodule K V) (p : I→ℝ) (l : ℝ) (S : Submodule K V)
    (hp : ∑ i,p i=1) :
    loss B p l S=l*(∑ i,p i*(finrank K (B i):ℝ))+
      (1-l)*(finrank K S:ℝ)-∑ i,p i*(finrank K (B i⊓S : Submodule K V):ℝ) := by
  unfold loss
  have hterm (i : I) : p i*(l*(dist (B i) S:ℝ)+(1-l)*(dist S (B i):ℝ))=
      p i*(l*((finrank K (B i):ℝ)-finrank K (B i⊓S : Submodule K V))+
        (1-l)*((finrank K S:ℝ)-finrank K (B i⊓S : Submodule K V))) := by
    rw [dist_cast,dist_cast,inf_comm S (B i)]
  simp_rw [hterm]
  have he (i : I) : p i*(l*((finrank K (B i):ℝ)-finrank K (B i⊓S : Submodule K V))+
      (1-l)*((finrank K S:ℝ)-finrank K (B i⊓S : Submodule K V)))=
      l*(p i*(finrank K (B i):ℝ))+(1-l)*(p i*(finrank K S:ℝ))-
        p i*(finrank K (B i⊓S : Submodule K V):ℝ) := by ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hp,one_mul]

omit [Fintype I] in
theorem cut_rank_loss (A B H : Submodule K V) :
    finrank K (A⊓H : Submodule K V)-finrank K ((A⊓H)⊓B : Submodule K V)≤dist A B := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (A⊓H) (A⊓B)
  have hle : (A⊓H)⊔(A⊓B)≤A := sup_le inf_le_left inf_le_left
  have hdim := Submodule.finrank_mono hle
  have he : (A⊓H)⊓(A⊓B)=(A⊓H)⊓B := by ac_rfl
  rw [he] at hh
  unfold dist
  omega

/-- First direction of the near-minimum certificate: adding a target
orbit member controls the target's loss of dimension. -/
theorem near_outside_bound (B : I→Submodule K V) (p : I→ℝ) (l ε : ℝ)
    (hp : ∀ i,0≤p i) (hnorm : ∑ i,p i=1) (H A : Submodule K V) (k : ℕ)
    (hpair : ∀ i,dist A (B i)≤k)
    (hnear : ∀ S : Submodule K V,loss B p l H≤loss B p l S+ε) :
    l*(dist A H:ℝ)≤(k:ℝ)+ε := by
  classical
  let S:=H⊔A
  let b:ℝ:=dist A H
  have hdim : (finrank K S:ℝ)=(finrank K H:ℝ)+b := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq H A
    have hhR : (finrank K S:ℝ)+finrank K (H⊓A : Submodule K V)=
        (finrank K H:ℝ)+finrank K A := by exact_mod_cast hh
    unfold b
    rw [dist_cast,inf_comm A H]
    linarith
  have hinc (i : I) : b-(k:ℝ)≤(finrank K (B i⊓S : Submodule K V):ℝ)-
      finrank K (B i⊓H : Submodule K V) := by
    have hs := profile_super B H A i
    have hle := Submodule.finrank_mono (inf_le_right : B i⊓(H⊓A)≤H⊓A)
    unfold profile at hs
    have hh := hpair i
    have hQ : (dist A (B i):ℝ)≤k := by exact_mod_cast hh
    rw [dist_cast] at hQ
    have hsr : (finrank K (B i⊓H : Submodule K V):ℝ)+finrank K (B i⊓A : Submodule K V)≤
        (finrank K (B i⊓(H⊓A) : Submodule K V):ℝ)+finrank K (B i⊓S : Submodule K V) := by exact_mod_cast hs
    have hlR : (finrank K (B i⊓(H⊓A) : Submodule K V):ℝ)≤finrank K (H⊓A : Submodule K V) := by exact_mod_cast hle
    unfold b
    rw [dist_cast,inf_comm A H]
    rw [inf_comm A (B i)] at hQ
    linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (hinc i) (hp i))
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hnorm,one_mul] at hsum
  have hh := hnear S
  rw [loss_expand B p l H hnorm,loss_expand B p l S hnorm,hdim] at hh
  change l*b≤(k:ℝ)+ε
  nlinarith

omit [Fintype I] [FiniteDimensional K V] in
theorem comap_rank_inf (H A : Submodule K V) :
    finrank K (A.comap H.subtype)=finrank K (H⊓A : Submodule K V) := by
  have he : (A.comap H.subtype).map H.subtype=H⊓A := by
    rw [Submodule.map_comap_eq,Submodule.range_subtype]
  rw [← he,Submodule.finrank_map_subtype_eq]

/-- Real dual-packing certificate: tests in H's actual algebraic dual
are controlled by shrinking H using their coannihilator. -/
theorem dual_feasible_near (B : I→Submodule K V) (p : I→ℝ) (l ε : ℝ)
    (_hp : ∀ i,0≤p i) (hnorm : ∑ i,p i=1) (hl : 0<l) (hε : 0≤ε)
    (H : Submodule K V) (hnear : ∀ S : Submodule K V,loss B p l H≤loss B p l S+ε) :
    let U : I→Submodule K (Module.Dual K H) := fun i=>( (B i).comap H.subtype).dualAnnihilator
    ∀ J : Submodule K (Module.Dual K H),
      ∑ i,(p i/(l+ε))*(profile U J i:ℝ)≤(finrank K J:ℝ) := by
  classical
  dsimp only
  let C : I→Submodule K H := fun i=>(B i).comap H.subtype
  let U : I→Submodule K (Module.Dual K H) := fun i=>(C i).dualAnnihilator
  intro J
  let S0 := J.dualCoannihilator
  let S : Submodule K V := S0.map H.subtype
  have hJ : S0.dualAnnihilator=J := Subspace.dualCoannihilator_dualAnnihilator_eq
  have hd : finrank K J+finrank K S0=finrank K H := Subspace.finrank_add_finrank_dualCoannihilator_eq J
  have hS : finrank K S=finrank K S0 := Submodule.finrank_map_subtype_eq H S0
  have hmapC (i : I) : (C i).map H.subtype=B i⊓H := by
    unfold C
    rw [Submodule.map_comap_eq,Submodule.range_subtype,inf_comm]
  have hmapInf (i : I) : ((C i)⊓S0).map H.subtype=B i⊓S := by
    have he : ((C i)⊓S0).map H.subtype=(C i).map H.subtype⊓S0.map H.subtype := by
      symm
      rw [Submodule.map_inf_eq_map_inf_comap,Submodule.comap_map_eq_of_injective Subtype.val_injective]
    rw [he]
    rw [hmapC]
    change (B i⊓H)⊓S=B i⊓S
    have hle : S≤H := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
      exact w.property
    rw [inf_assoc,inf_eq_right.mpr hle]
  have hpdim (i : I) : finrank K (U i⊓J : Submodule K (Module.Dual K H))+
      finrank K (B i⊓H : Submodule K V)=finrank K J+finrank K (B i⊓S : Submodule K V) := by
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (C i⊔S0)
    rw [Submodule.dualAnnihilator_sup_eq,hJ] at h1
    change finrank K (C i⊔S0 : Submodule K H)+finrank K (U i⊓J : Submodule K (Module.Dual K H))=finrank K H at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (C i) S0
    have hC : finrank K (C i)=finrank K (B i⊓H : Submodule K V) := by
      rw [← hmapC,Submodule.finrank_map_subtype_eq]
    have hI : finrank K (C i⊓S0 : Submodule K H)=finrank K (B i⊓S : Submodule K V) := by
      rw [← hmapInf,Submodule.finrank_map_subtype_eq]
    omega
  have hsum (i : I) : (profile U J i:ℝ)+(finrank K (B i⊓H : Submodule K V):ℝ)=
      (finrank K J:ℝ)+finrank K (B i⊓S : Submodule K V) := by exact_mod_cast hpdim i
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>congrArg (fun z:ℝ=>p i*z) (hsum i))
  simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hnorm,one_mul] at hs
  have hnear' := hnear S
  rw [loss_expand B p l H hnorm,loss_expand B p l S hnorm] at hnear'
  have hdR : (finrank K H:ℝ)=(finrank K J:ℝ)+finrank K S := by
    rw [hS]; exact_mod_cast hd.symm
  have hbound : ∑ i,p i*(profile U J i:ℝ)≤l*(finrank K J:ℝ)+ε := by nlinarith [hdR]
  have hlε : 0<l+ε := by linarith
  change ∑ i,(p i/(l+ε))*(profile U J i:ℝ)≤(finrank K J:ℝ)
  by_cases h0 : finrank K J=0
  · have hJ0 : J=⊥ := Submodule.finrank_eq_zero.mp h0
    simp [hJ0,profile_bot]
  have hJpos : (1:ℝ)≤finrank K J := by exact_mod_cast (show 1≤finrank K J by omega)
  have hh : ∑ i,p i*(profile U J i:ℝ)≤(l+ε)*(finrank K J:ℝ) := by
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hJpos)]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  exact (div_le_iff₀ hlε).2 (by nlinarith)

end DotExplore.SingleOrbit

end
