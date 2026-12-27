module
public import MultiOrbit.MultiOrbitEquality
public import FractionalOrbit.DesignGapInfinite
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.MultiOrbit
open AdaptiveWords DotExplore.Packing DotExplore.SingleOrbit
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V]

/-- Two genuine embeddings in V×K: one fixes the new coordinate to zero,
the other adds the whole common new line. -/
def highLift (A : Submodule K V) : Submodule K (V×K) := A.prod ⊥
def lowLift (A : Submodule K V) : Submodule K (V×K) := A.prod ⊤
def basePlane : Submodule K (V×K) := (⊤ : Submodule K V).prod ⊥
def baseTest (A : Submodule K (V×K)) : Submodule K V := A.comap (LinearMap.inl K V K)

theorem lift_ranks (A : Submodule K V) :
    finrank K (highLift A)=finrank K A ∧ finrank K (lowLift A)=finrank K A+1 := by
  unfold highLift lowLift
  rw [(Submodule.prodEquiv A ⊥).finrank_eq,(Submodule.prodEquiv A ⊤).finrank_eq,
    Module.finrank_prod,Module.finrank_prod,finrank_bot,finrank_top,Module.finrank_self]
  simp

omit [FiniteDimensional K V] in
theorem high_inter_rank (A : Submodule K V) (J : Submodule K (V×K)) :
    finrank K (highLift A⊓J : Submodule K (V×K))=finrank K (A⊓baseTest J : Submodule K V) := by
  have he : (A⊓baseTest J).map (LinearMap.inl K V K)=highLift A⊓J := by
    ext z
    rcases z with ⟨v,s⟩
    constructor
    · rintro ⟨u,hu,hz⟩
      change (u,0)=(v,s) at hz
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
      exact ⟨⟨hu.1,by simp⟩,hu.2⟩
    · rintro ⟨hz,hJ⟩
      have hz' : v∈A ∧ s∈(⊥ : Submodule K K) := hz
      have hs : s=0 := by simpa using hz'.2
      subst s
      exact ⟨v,⟨hz'.1,hJ⟩,rfl⟩
  rw [←he]
  exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm

theorem low_inter_rank_le (A : Submodule K V) (J : Submodule K (V×K)) :
    finrank K (lowLift A⊓J : Submodule K (V×K))≤
      finrank K (A⊓baseTest J : Submodule K V)+relDist J (basePlane : Submodule K (V×K)) := by
  let L:=lowLift A⊓J
  have hh:=relDist_rank_add L (basePlane : Submodule K (V×K))
  have he : L⊓(basePlane : Submodule K (V×K))=highLift A⊓J := by
    unfold L lowLift highLift basePlane
    rw [show (A.prod (⊤ : Submodule K K)⊓J)⊓((⊤ : Submodule K V).prod (⊥ : Submodule K K)) =
      (A.prod (⊤ : Submodule K K)⊓((⊤ : Submodule K V).prod (⊥ : Submodule K K)))⊓J by ac_rfl,
      Submodule.prod_inf_prod,inf_top_eq,top_inf_eq]
  rw [he,high_inter_rank] at hh
  have hmono:=relDist_mono_left (A:=L) (A':=J) (B:=basePlane) inf_le_right (by unfold relFinite; infer_instance)
  change finrank K L≤_
  omega

theorem base_rank_add (J : Submodule K (V×K)) :
    finrank K J=finrank K (baseTest J)+relDist J (basePlane : Submodule K (V×K)) := by
  have hh := relDist_rank_add J (basePlane : Submodule K (V×K))
  have he : J⊓(basePlane : Submodule K (V×K))=highLift (⊤ : Submodule K V)⊓J := inf_comm _ _
  rw [he,high_inter_rank,top_inf_eq] at hh
  omega

/-- Exact all-test feasibility of the common-line completion. No
simultaneous coordinate basis or special test space is assumed. -/
theorem augmented_feasible [Fintype I] [Fintype J]
    (U : I→Submodule K V) (W : J→Submodule K V) (x : I→ℚ) (y : J→ℚ)
    (_hx : ∀ i,0≤x i) (hy : ∀ j,0≤y j) (hfx : feasible U x) (hfy : feasible W y)
    (c d : ℚ) (hc : 0≤c) (hd : 0≤d) (hcd : c+d=1)
    (hdy : d*(∑ j,y j)≤1) :
    feasible (Sum.elim (fun i=>highLift (U i)) (fun j=>lowLift (W j)))
      (Sum.elim (fun i=>c*x i) (fun j=>d*y j)) := by
  intro A
  unfold rowValue profile
  rw [Fintype.sum_sum_type]
  change (∑ i,c*x i*(finrank K (highLift (U i)⊓A : Submodule K (V×K)):ℚ))+
    (∑ j,d*y j*(finrank K (lowLift (W j)⊓A : Submodule K (V×K)):ℚ))≤finrank K A
  have he (i : I) : finrank K (highLift (U i)⊓A : Submodule K (V×K))=
      finrank K (U i⊓baseTest A : Submodule K V) := high_inter_rank _ _
  simp_rw [he]
  have hhi : ∑ i,c*x i*(finrank K (U i⊓baseTest A : Submodule K V):ℚ)≤
      c*(finrank K (baseTest A):ℚ) := by
    calc
      _=c*(∑ i,x i*(finrank K (U i⊓baseTest A : Submodule K V):ℚ)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _≤_ := mul_le_mul_of_nonneg_left (hfx (baseTest A)) hc
  let q:ℚ := relDist A (basePlane : Submodule K (V×K))
  have hlow : ∑ j,d*y j*(finrank K (lowLift (W j)⊓A : Submodule K (V×K)):ℚ)≤
      d*(finrank K (baseTest A):ℚ)+q := by
    calc
      _≤∑ j,d*y j*((finrank K (W j⊓baseTest A : Submodule K V):ℚ)+q) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hd (hy j))
        unfold q
        exact_mod_cast low_inter_rank_le (W j) A
      _=d*(∑ j,y j*(finrank K (W j⊓baseTest A : Submodule K V):ℚ))+
          d*(∑ j,y j)*q := by
        rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _≤_ := by
        have h1:=mul_le_mul_of_nonneg_left (hfy (baseTest A)) hd
        have h2:=mul_le_mul_of_nonneg_right hdy (show 0≤q by unfold q; positivity)
        change d*(∑ j,y j*(finrank K (W j⊓baseTest A : Submodule K V):ℚ))≤_ at h1
        linarith
  have hbase : (finrank K A:ℚ)=(finrank K (baseTest A):ℚ)+q := by unfold q; exact_mod_cast base_rank_add A
  rw [hbase]
  have heq := congrArg (fun x:ℚ=>x*(finrank K (baseTest A):ℚ)) hcd
  linarith

/-- For an irreducible action, any positive packing mass strictly below
D/r is realized by a finite law on actual word images. -/
theorem irreducible_word_packing_mass (T : I→V→ₗ[K]V)
    (hinj : ∀ i,Function.Injective (T i)) (hirr : irreducible T)
    (W : Submodule K V) (hD : 1<finrank K V) (_hr : 0<finrank K W)
    (M : ℚ) (hM : 0<M) (hMlt : M*(finrank K W:ℚ)<(finrank K V:ℚ)) :
    ∃ (cs : List (Option I)) (x : ↥(coinSet cs.length)→ℚ),
      (∀ i,0≤x i) ∧ feasible (fun i=>W.map (word T (selected cs i.val))) x ∧
      ∑ i,x i=M := by
  classical
  let D:=finrank K V
  let r:=finrank K W
  let n:=D-1
  have hn : 0<n := by omega
  have hDn : n+1=D := by omega
  have hrD : r≤n+1 := by rw [hDn]; exact Submodule.finrank_le W
  have hdp : 0<(D:ℚ) := by exact_mod_cast (show 0<D by omega)
  have hlt : (r:ℚ)/(D:ℚ)<1/M := by
    apply (div_lt_div_iff₀ hdp hM).mpr
    calc
      (r:ℚ)*M=M*r := mul_comm _ _
      _<D := hMlt
      _=1*D := by ring
  let ε:= (1/M-(r:ℚ)/(D:ℚ))/2
  have hε : 0<ε := by unfold ε; linarith
  have hobs (A : Submodule K V) (hA : FiniteDimensional K A) (hd : finrank K A<n+1)
      (hi : ∀ i,A.map (T i)≤A) : W⊓A=⊥ := by
    rcases hirr A hi with he|he
    · rw [he,inf_bot_eq]
    · rw [he,finrank_top,hDn] at hd
      exact (lt_irrefl _ hd).elim
  obtain ⟨cs,hcs⟩ := uniform_epsilon T hinj W n hn hrD hobs ε hε
  let S:=coinSet cs.length
  let x : S→ℚ := fun i=>M*coinWeight cs.length i.val
  refine ⟨cs,x,fun i=>mul_nonneg hM.le (coinWeight_nonneg cs.length i.val i.property),?_,?_⟩
  · intro A
    by_cases hz : finrank K A=0
    · have he : A=⊥ := Submodule.finrank_eq_zero.mp hz
      rw [he]
      simp [rowValue,profile_bot]
    have hrow : rowValue x (profile (fun i:S=>W.map (word T (selected cs i.val))) A)=
        M*mean S (coinWeight cs.length) T W (selected cs) A := by
      unfold rowValue mean
      simp only [x,S,profile,score]
      rw [←Finset.sum_subtype (coinSet cs.length) (fun _=>Iff.rfl)
        (fun i=>M*coinWeight cs.length i*(finrank K (W.map (word T (selected cs i))⊓A : Submodule K V):ℚ)),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hrow]
    have hm := hcs A inferInstance
    have hline : line r n (finrank K A)=(r:ℚ)/(D:ℚ)*(finrank K A:ℚ) := by
      unfold line
      have he : (n:ℚ)+1=(D:ℚ) := by exact_mod_cast hDn
      rw [he]
      ring
    change _≤line r n _+ε at hm
    rw [hline] at hm
    have hdim : (1:ℚ)≤finrank K A := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hρ : (r:ℚ)/(D:ℚ)+ε≤1/M := by unfold ε; linarith
    have hx := mul_le_mul_of_nonneg_left hm hM.le
    have h2:=mul_le_mul_of_nonneg_right hρ (show 0≤(finrank K A:ℚ) by positivity)
    have h3:=mul_nonneg hε.le (sub_nonneg.mpr hdim)
    have h4 : M*(1/M)=1 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h2 hM.le
    nlinarith [mul_nonneg hM.le h3]
  · unfold x
    rw [←Finset.sum_subtype S (fun _=>Iff.rfl) (fun i=>M*coinWeight cs.length i),←Finset.mul_sum]
    rw [show S=coinSet cs.length from rfl,coinWeight_norm,mul_one]

end DotExplore.MultiOrbit

end
