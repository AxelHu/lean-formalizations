module
public import MultiOrbit.MultiOrbitAugmentPacking
public import MultiOrbit.MultiOrbitArbitraryAmbient
public import FractionalOrbit.OrbitAttainmentGap

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.MultiOrbit
open AdaptiveWords DotExplore.Packing DotExplore.SingleOrbit
variable {K V I X : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V]

/-- The actual augmented word family, indexed by the two finite coin laws. -/
def completedWords (T : I→V→ₗ[K]V) (W E : Submodule K V)
    (cs ds : List (Option I)) :
    (↥(coinSet cs.length) ⊕ ↥(coinSet ds.length)) → Submodule K (V×K) :=
  Sum.elim (fun i=>highLift (W.map (word T (selected cs i.val))))
    (fun j=>lowLift (E.map (word T (selected ds j.val))))

/-- Completion by a common new line yields an actual finite extremal
packing in the augmented orbit, even for infinite original orbits. -/
theorem mixed_completion_attainment (T : I→V→ₗ[K]V)
    (hinj : ∀ i,Function.Injective (T i)) (hirr : irreducible T)
    (k : ℕ) (hk : 0<k) (hD : finrank K V=k^2+k)
    (W E : Submodule K V) (hW : finrank K W=k+1) (hE : finrank K E=k)
    (hhigh : ∀ a b : List I,1≤finrank K
      (W.map (word T a)⊓W.map (word T b) : Submodule K V))
    (hcross : ∀ a b : List I,1≤finrank K
      (W.map (word T a)⊓E.map (word T b) : Submodule K V)) :
    ∃ (cs ds : List (Option I)) (z : ↥(coinSet cs.length)⊕↥(coinSet ds.length)→ℚ),
      (∀ i,0≤z i) ∧ feasible (completedWords T W E cs ds) z ∧
      (∀ i,finrank K (completedWords T W E cs ds i)=k+1) ∧
      (∀ i j,1≤finrank K (completedWords T W E cs ds i⊓completedWords T W E cs ds j :
        Submodule K (V×K))) ∧ ∑ i,z i=(k:ℚ)+1/((k:ℚ)+1) := by
  classical
  let r:=k+1
  let v:=k^2+k+1
  let α:ℚ:=(k:ℚ)+1/(r:ℚ)
  let γ:ℚ:=(r:ℚ)*(v-1:ℕ)/((1:ℚ)*(v-1:ℕ)+((r:ℚ)-1))
  have hkr : 0<(k:ℚ) := by exact_mod_cast hk
  have hr : 0<(r:ℚ) := by unfold r; positivity
  have hγ : γ=(k:ℚ)+1/((k:ℚ)+2) := by
    unfold γ v r
    push_cast [Nat.cast_sub (show 1≤k^2+k+1 by omega)]
    ring_nf
    have hden : (k:ℚ)*2+(k:ℚ)^2≠0 := by positivity
    field_simp [hden]
    ring
  have hα : α=(k:ℚ)+1/((k:ℚ)+1) := by unfold α r; push_cast; rfl
  have hgap : γ<α := by
    rw [hγ,hα]
    have h := one_div_lt_one_div_of_lt (show 0<(k:ℚ)+1 by positivity) (show (k:ℚ)+1<(k:ℚ)+2 by linarith)
    linarith
  let δ:=min ((k:ℚ)/2) ((α-γ)/2)
  have hδ : 0<δ := lt_min (by positivity) (by linarith)
  have hδk : δ≤(k:ℚ)/2 := min_le_left _ _
  have hδg : δ≤(α-γ)/2 := min_le_right _ _
  let M:ℚ:=(k:ℚ)-δ
  let N:ℚ:=(r:ℚ)-δ
  have hM : 0<M := by unfold M; linarith
  have hN : 0<N := by unfold N r; push_cast; linarith
  have hMlt : M*(finrank K W:ℚ)<(finrank K V:ℚ) := by
    rw [hW,hD]
    unfold M
    push_cast
    nlinarith [mul_pos hδ (show 0<(k:ℚ)+1 by positivity)]
  have hNlt : N*(finrank K E:ℚ)<(finrank K V:ℚ) := by
    rw [hE,hD]
    unfold N r
    push_cast
    nlinarith [mul_pos hδ hkr]
  have hD1 : 1<finrank K V := by rw [hD]; nlinarith
  obtain ⟨cs,x,hx,hfx,hxsum⟩:=irreducible_word_packing_mass T hinj hirr W hD1 (by omega) M hM hMlt
  obtain ⟨ds,y,hy,hfy,hysum⟩:=irreducible_word_packing_mass T hinj hirr E hD1 (by omega) N hN hNlt
  let S:=↥(coinSet cs.length)
  let R:=↥(coinSet ds.length)
  let U : S→Submodule K V := fun i=>W.map (word T (selected cs i.val))
  let L : R→Submodule K V := fun j=>E.map (word T (selected ds j.val))
  let B : S⊕R→Submodule K (V×K) := Sum.elim (fun i=>highLift (U i)) (fun j=>lowLift (L j))
  let c:ℚ:=(k:ℚ)/r
  let d:ℚ:=1/(r:ℚ)
  have hc : 0≤c := by unfold c; positivity
  have hd : 0≤d := by unfold d; positivity
  have hcd : c+d=1 := by unfold c d r; push_cast; field_simp
  have hdy : d*(∑ j,y j)≤1 := by
    rw [hysum]
    unfold d N
    have hh := mul_nonneg (one_div_nonneg.mpr hr.le) hδ.le
    have he : 1/(r:ℚ)*(r:ℚ)=1 := by field_simp
    nlinarith
  let z : S⊕R→ℚ := Sum.elim (fun i=>c*x i) (fun j=>d*y j)
  have hz (i : S⊕R) : 0≤z i := by
    rcases i with i|j
    · exact mul_nonneg hc (hx i)
    · exact mul_nonneg hd (hy j)
  have hfeas : feasible B z := augmented_feasible U L x y hx hy hfx hfy c d hc hd hcd hdy
  have hUr (i : S) : finrank K (U i)=r := by
    unfold U r
    rw [←(Submodule.equivMapOfInjective _ (word_injective T hinj _) _).finrank_eq,hW]
  have hLr (j : R) : finrank K (L j)=k := by
    unfold L
    rw [←(Submodule.equivMapOfInjective _ (word_injective T hinj _) _).finrank_eq,hE]
  have hBr (i : S⊕R) : finrank K (B i)=r := by
    rcases i with i|j
    · exact (lift_ranks (U i)).1.trans (hUr i)
    · exact (lift_ranks (L j)).2.trans (by rw [hLr j])
  have hBint (i j : S⊕R) : 1≤finrank K (B i⊓B j : Submodule K (V×K)) := by
    rcases i with i|i <;> rcases j with j|j
    · change 1≤finrank K (highLift (U i)⊓highLift (U j):Submodule K (V×K))
      unfold highLift
      rw [Submodule.prod_inf_prod,inf_idem]
      change 1≤finrank K (highLift (U i⊓U j))
      rw [(lift_ranks _).1]
      exact hhigh _ _
    · change 1≤finrank K (highLift (U i)⊓lowLift (L j):Submodule K (V×K))
      unfold highLift lowLift
      rw [Submodule.prod_inf_prod,inf_top_eq]
      change 1≤finrank K (highLift (U i⊓L j))
      rw [(lift_ranks _).1]
      exact hcross _ _
    · change 1≤finrank K (lowLift (L i)⊓highLift (U j):Submodule K (V×K))
      rw [inf_comm]
      unfold highLift lowLift
      rw [Submodule.prod_inf_prod,inf_top_eq]
      change 1≤finrank K (highLift (U j⊓L i))
      rw [(lift_ranks _).1]
      exact hcross _ _
    · change 1≤finrank K (lowLift (L i)⊓lowLift (L j):Submodule K (V×K))
      unfold lowLift
      rw [Submodule.prod_inf_prod,inf_idem]
      change 1≤finrank K (lowLift (L i⊓L j))
      rw [(lift_ranks _).2]
      omega
  have hv : (v:ℚ)=(r:ℚ)*(((r:ℚ)-1)/(1:ℚ)+1/(r:ℚ)) := by
    unfold v r
    push_cast
    field_simp
    ring
  have hex : ∃ w:S⊕R→ℚ,(∀ i,0≤w i) ∧ feasible B w ∧ ∑ i,w i=α := by
    by_contra! hn
    have hα' : ((r:ℚ)-1)/(1:ℚ)+1/(r:ℚ)=α := by unfold α r; push_cast; ring
    have hno' (w:S⊕R→ℚ) (hw:∀ i,0≤w i) (hf:feasible B w) :
        ∑ i,w i≠((r:ℚ)-1)/(1:ℚ)+1/(r:ℚ) := by rw [hα']; exact hn w hw hf
    have hb := fractional_no_equality B r 1 v (by decide) (by unfold r; omega)
      (by unfold v; nlinarith) hv hBr hBint hno' z hz hfeas
    change ∑ i,z i≤γ at hb
    have hm : ∑ i,z i=c*M+d*N := by
      unfold z
      rw [Fintype.sum_sum_type]
      change (∑ i,c*x i)+(∑ j,d*y j)=_
      rw [←Finset.mul_sum,←Finset.mul_sum,hxsum,hysum]
    rw [hm] at hb
    have hmass : c*M+d*N=α-δ := by
      unfold c d M N α
      field_simp
      have he : (r:ℚ)=(k:ℚ)+1 := by unfold r; push_cast; rfl
      rw [he]
      ring
    rw [hmass] at hb
    linarith
  obtain ⟨w,hw,hfw,hmass⟩:=hex
  refine ⟨cs,ds,w,hw,hfw,hBr,hBint,?_⟩
  rw [hmass,hα]

/-- Design existence follows from the exact finite word packing. -/
theorem mixed_completion_design (T : I→V→ₗ[K]V)
    (hinj : ∀ i,Function.Injective (T i)) (hirr : irreducible T)
    (k : ℕ) (hk : 0<k) (hD : finrank K V=k^2+k)
    (W E : Submodule K V) (hW : finrank K W=k+1) (hE : finrank K E=k)
    (hhigh : ∀ a b : List I,1≤finrank K
      (W.map (word T a)⊓W.map (word T b) : Submodule K V))
    (hcross : ∀ a b : List I,1≤finrank K
      (W.map (word T a)⊓E.map (word T b) : Submodule K V)) :
    HasIncidenceDesign (k+1) 1 := by
  obtain ⟨cs,ds,z,hz,hfz,hr,hi,he⟩ :=
    mixed_completion_attainment T hinj hirr k hk hD W E hW hE hhigh hcross
  apply fractional_equality_design (completedWords T W E cs ds) (k+1) 1 (by decide) (by omega)
    hr hi z hz hfz
  rw [he]
  push_cast
  ring

/-- Both ambient possibilities at a sharp quadratic endpoint in a
jointly irreducible representation require a symmetric incidence design.
The lower branch uses completion by an extra common line. -/
theorem irreducible_sharp_requires_design (B : X→Submodule K V)
    (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (hirr : irreducible (fun i=>(T i).toLinearMap))
    (k : ℕ) (hk : 2≤k) (hpair : ∀ x y,dist (B x) (B y)≤k)
    (x y : X) (hx : k<finrank K (B x).dualAnnihilator) (hy : finrank K (B y)=k^2) :
    HasIncidenceDesign (k+1) 1 := by
  rcases irreducible_sharp_profile B T π hm hirr k hk hpair x y hx hy with ⟨hD,hprofile⟩|⟨_,_,hdesign⟩
  · let U (z : X):=(B z).dualAnnihilator
    let T' (i : I):=(T i).toLinearMap.dualMap
    have hT' : ∀ i,Function.Injective (T' i) := fun i=>LinearMap.dualMap_injective_of_surjective (T i).surjective
    have hI' : irreducible T' := dual_irreducible _ hirr
    have hm' (i : I) (z : X) : ∃ w,(U z).map (T' i)=U w :=
      ⟨(π i).symm z,dual_map_family B (T i) (π i) (hm i) z⟩
    have hD' : finrank K (Module.Dual K V)=k^2+k := by rw [Subspace.dual_finrank_eq,hD]
    have hW : finrank K (U x)=k+1 := by
      rcases hprofile x with h|h
      · omega
      · exact h
    have hE : finrank K (U y)=k := by
      have hh:=Subspace.finrank_add_finrank_dualAnnihilator_eq (B y)
      change finrank K (B y)+finrank K (U y)=finrank K V at hh
      omega
    have hcross (z : X) (l m : List I) : 1≤finrank K ((U x).map (word T' l)⊓
        (U z).map (word T' m) : Submodule K (Module.Dual K V)) := by
      obtain ⟨u,hu⟩:=word_family U T' hm' x l
      obtain ⟨w,hw⟩:=word_family U T' hm' z m
      have hd := (Submodule.equivMapOfInjective _ (word_injective T' hT' l) (U x)).finrank_eq
      rw [hW,hu] at hd
      rw [hu,hw]
      have hh:=dual_cross (B u) (B w) k (hpair w u)
      change finrank K (U u)-k≤_ at hh
      rw [←hd] at hh
      simpa [U] using hh
    exact mixed_completion_design T' hT' hI' k (by omega) hD' (U x) (U y)
      hW hE (hcross x) (hcross y)
  · exact hdesign

/-- A missing projective-plane incidence design improves the quadratic
bound by one for every finite-dimensional irreducible family, regardless
of ranks and number of orbits. -/
theorem irreducible_multi_orbit_no_design (B : X→Submodule K V)
    (T : I→V≃ₗ[K]V) (π : I→Equiv.Perm X)
    (hm : ∀ i x,(B x).map (T i).toLinearMap=B (π i x))
    (hirr : irreducible (fun i=>(T i).toLinearMap))
    (k : ℕ) (hk : 2≤k) (hpair : ∀ x y,dist (B x) (B y)≤k)
    (hno : ¬HasIncidenceDesign (k+1) 1) :
    ∃ H : Submodule K V,(H=⊥ ∨ H=⊤) ∧ (∀ i,H.map (T i).toLinearMap=H) ∧
      ∀ x,dist H (B x)≤k ∧ dist (B x) H≤k^2-1 := by
  classical
  by_cases hex : ∃ x,k<finrank K (B x).dualAnnihilator
  · obtain ⟨x,hx⟩:=hex
    refine ⟨⊥,Or.inl rfl,fun i=>by simp,fun y=>?_⟩
    have hh:=(irreducible_mixed_rank_bound B T π hm hirr k hpair x y hx).1
    have hn : finrank K (B y)≠k^2 := fun he=>hno (irreducible_sharp_requires_design B T π hm hirr k hk hpair x y hx he)
    unfold dist
    rw [bot_inf_eq,inf_bot_eq,finrank_bot]
    omega
  · push Not at hex
    refine ⟨⊤,Or.inr rfl,fun i=>by rw [Submodule.map_top,LinearMap.range_eq_top.mpr (T i).surjective],fun y=>?_⟩
    have hdim:=Subspace.finrank_add_finrank_dualAnnihilator_eq (B y)
    have h:=hex y
    unfold dist
    rw [top_inf_eq,inf_top_eq,finrank_top]
    omega

end DotExplore.MultiOrbit

end
