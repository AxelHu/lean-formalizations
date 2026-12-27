module
public import MultiOrbit.MultiOrbitArbitraryAmbient

@[expose] public section

open Module
namespace DotExplore.MultiOrbit
open AdaptiveWords DotExplore.Packing DotExplore.SingleOrbit
variable {K V X G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- A finite-rank member of a bounded commensurable family in an
infinite-dimensional irreducible group representation has rank at most k.
Otherwise the actual intersecting word orbit gives a nonzero finite
invariant obstacle, contradicting irreducibility. -/
theorem infinite_irreducible_finite_rank_le (ρ : G→* (V≃ₗ[K]V))
    (B : X→Submodule K V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (ρ g).toLinearMap=B (π g x))
    (hI : ∀ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H)→H=⊥ ∨ H=⊤)
    (hInf : ¬FiniteDimensional K V) (k : ℕ)
    (hd : ∀ x y,relDist (B x) (B y)≤k)
    (x : X) (hfinite : FiniteDimensional K (B x)) :
    finrank K (B x)≤k := by
  classical
  by_contra! hn
  let T (g : G):=(ρ g).toLinearMap
  have hinj (g : G) : Function.Injective (T g) := (ρ g).injective
  let r:=finrank K (B x)
  let t:=r-k
  have ht : 0<t := by omega
  have htr : t≤r := Nat.sub_le _ _
  have hw (l : List G) : ∃ z,(B x).map (word T l)=B z := by
    induction l with
    | nil => exact ⟨x,by simp [word]⟩
    | cons g l ih =>
      obtain ⟨z,hz⟩:=ih
      exact ⟨π g z,by simp only [word,Submodule.map_comp,hz]; exact hm g z⟩
  have hpair (l m : List G) : t≤finrank K ((B x).map (word T l)⊓(B x).map (word T m) : Submodule K V) := by
    obtain ⟨u,hu⟩:=hw l
    obtain ⟨v,hv⟩:=hw m
    have hdim : finrank K ((B x).map (word T l))=r :=
      (Submodule.equivMapOfInjective _ (word_injective T hinj l) _).finrank_eq.symm
    have hfd : FiniteDimensional K ((B x).map (word T l)) := inferInstance
    rw [hu] at hfd hdim ⊢
    rw [hv]
    have hh:=relDist_rank_add (B u) (B v)
    have hd':=hd u v
    omega
  obtain ⟨H,hfinH,_,hInv,hnz⟩:=invariant_obstacle_t_intersecting T hinj (B x) r t
    (by omega) ht htr rfl hpair
  have hInv' (g : G) : H.map (ρ g).toLinearMap=H := by
    have he := (Submodule.equivMapOfInjective _ (ρ g).injective H).finrank_eq
    exact Submodule.eq_of_le_of_finrank_eq (hInv g) he.symm
  rcases hI H hInv' with he|he
  · rw [he,inf_bot_eq] at hnz
    exact hnz rfl
  · rw [he] at hfinH
    exact hInf ((Submodule.topEquiv : (⊤ : Submodule K V) ≃ₗ[K] V).finiteDimensional)

/-- The infinite-dimensional irreducible case actually has the stronger
symmetric linear one-sided bound k,k, not merely k,k². -/
theorem infinite_irreducible_multi_orbit_linear (ρ : G→* (V≃ₗ[K]V))
    (B : X→Submodule K V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (ρ g).toLinearMap=B (π g x))
    (hI : ∀ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H)→H=⊥ ∨ H=⊤)
    (hInf : ¬FiniteDimensional K V) (k : ℕ)
    (hf : ∀ x y,relFinite (B x) (B y)) (hd : ∀ x y,relDist (B x) (B y)≤k) :
    ∃ H : Submodule K V,(H=⊥ ∨ H=⊤) ∧ (∀ g,H.map (ρ g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧
        relDist H (B x)≤k ∧ relDist (B x) H≤k := by
  obtain ⟨H,h0,hInv,hbound⟩:=irreducible_group_multi_orbit_quadratic ρ B π hm hI k hf hd
  refine ⟨H,h0,hInv,fun x=>?_⟩
  obtain ⟨hH,hx,hdH,hdb⟩:=hbound x
  refine ⟨hH,hx,hdH,?_⟩
  rcases h0 with he|he
  · have hfinite : FiniteDimensional K (B x) := (relative_finite_zero (B x)).mp (he ▸ hx)
    have hh:=infinite_irreducible_finite_rank_le ρ B π hm hI hInf k hd x hfinite
    rw [he]
    have hzero := relDist_rank_add (B x) (⊥ : Submodule K V)
    rw [inf_bot_eq,finrank_bot,add_zero] at hzero
    exact hzero.trans_le hh
  · rw [he]
    have hm' : (B x).map (⊤ : Submodule K V).mkQ=⊥ := by
      apply le_antisymm _ bot_le
      apply Submodule.map_le_iff_le_comap.mpr
      change B x≤LinearMap.ker (⊤ : Submodule K V).mkQ
      rw [Submodule.ker_mkQ]
      exact le_top
    unfold relDist
    rw [hm',finrank_bot]
    omega
end DotExplore.MultiOrbit

end
