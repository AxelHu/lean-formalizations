module
public import SingleOrbit.SingleOrbitReader

@[expose] public section

open scoped BigOperators
namespace DotExplore.SingleOrbit

/-- One-interval form of the Polishchuk--Ryan selection argument.
The finite-law algebra is captured by the exact midpoint identity.
All inequalities are quantitative; no compactness of the group or
amenability is assumed. -/
theorem near_selector {S M G : Type*} [Lattice S] [Nonempty S] [Nonempty M]
    (f : M→ℝ→S→ℝ) (height : S→ℤ) (g : G→Equiv.Perm S)
    (mix : M→G→M) (N : ℕ)
    (t : Fin (2*N+2)→ℝ) (δ τ R : ℝ)
    (hδ : 0<δ) (hsmall : 8*δ<1) (hτ : 4*δ≤τ)
    (hgap : ∀ i j,i<j→ 16*δ<t j-t i)
    (hf0 : ∀ μ i s,0≤f μ (t i) s)
    (hfR : ∀ μ i,∃ s,f μ (t i) s≤R)
    (hsub : ∀ μ i s u,f μ (t i) (s⊓u)+f μ (t i) (s⊔u)≤
      f μ (t i) s+f μ (t i) u)
    (hslope : ∀ μ i j s u,
      (f μ (t j) s-f μ (t j) u)-(f μ (t i) s-f μ (t i) u)=
        (t j-t i)*((height s:ℝ)-(height u:ℝ)))
    (hheight : ∀ s u,s<u→ height s<height u)
    (hbounded : ∀ μ i s,f μ (t i) s≤R+1→ -(N:ℤ)≤height s ∧ height s≤(N:ℤ))
    (hmix : ∀ μ h i s,f (mix μ h) (t i) s=
      (f μ (t i) s+f μ (t i) ((g h).symm s))/2) :
    ∃ μ i s,(∀ h,g h s=s) ∧ ∀ u,f μ (t i) s≤f μ (t i) u+τ := by
  classical
  let α (μ : M) (i : Fin (2*N+2)) := sInf (Set.range (f μ (t i)))
  have hbelow (μ : M) (i : Fin (2*N+2)) :
      BddBelow (Set.range (f μ (t i))) := ⟨0,by rintro _ ⟨s,rfl⟩; exact hf0 μ i s⟩
  have hle (μ : M) (i : Fin (2*N+2)) (s : S) : α μ i≤f μ (t i) s :=
    csInf_le (hbelow μ i) (Set.mem_range_self s)
  have hα0 (μ : M) (i : Fin (2*N+2)) : 0≤α μ i :=
    le_csInf (Set.range_nonempty _) (by rintro _ ⟨s,rfl⟩; exact hf0 μ i s)
  have hαR (μ : M) (i : Fin (2*N+2)) : α μ i≤R := by
    obtain ⟨s,hs⟩:=hfR μ i
    exact (hle μ i s).trans hs
  have happrox (μ : M) (i : Fin (2*N+2)) (e : ℝ) (he : 0<e) :
      ∃ s,f μ (t i) s<α μ i+e := by
    have hh : sInf (Set.range (f μ (t i)))<α μ i+e := by change α μ i<α μ i+e; linarith
    obtain ⟨x,⟨s,rfl⟩,hs⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hh
    exact ⟨s,hs⟩
  let A (μ : M) := ∑ i,α μ i
  have habove : BddAbove (Set.range A) := by
    refine ⟨(2*N+2:ℕ)*R,?_⟩
    rintro _ ⟨μ,rfl⟩
    unfold A
    calc
      ∑ i,α μ i≤∑ _ : Fin (2*N+2),R := Finset.sum_le_sum (fun i _=>hαR μ i)
      _= _ := by simp
  obtain ⟨_,⟨μ,rfl⟩,hμ⟩ := exists_lt_of_lt_csSup (Set.range_nonempty A)
    (show sSup (Set.range A)-δ<sSup (Set.range A) by linarith)
  have hmixα (h : G) (i : Fin (2*N+2)) : α μ i≤α (mix μ h) i := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨s,rfl⟩
    rw [hmix]
    have h1:=hle μ i s
    have h2:=hle μ i ((g h).symm s)
    linarith
  have hmixαupper (h : G) (i : Fin (2*N+2)) : α (mix μ h) i≤α μ i+δ := by
    have hsum : A (mix μ h)≤sSup (Set.range A) := le_csSup habove (Set.mem_range_self _)
    have hrest : ∑ j∈Finset.univ.erase i,α μ j≤∑ j∈Finset.univ.erase i,α (mix μ h) j :=
      Finset.sum_le_sum (fun j _=>hmixα h j)
    have ha := Finset.sum_erase_add (Finset.univ : Finset (Fin (2*N+2))) (α μ) (Finset.mem_univ i)
    have hb := Finset.sum_erase_add (Finset.univ : Finset (Fin (2*N+2))) (α (mix μ h)) (Finset.mem_univ i)
    unfold A at hsum hμ
    linarith
  let near (i : Fin (2*N+2)) (s : S) := f μ (t i) s≤α μ i+4*δ
  have hex (i : Fin (2*N+2)) : ∃ s,near i s := by
    obtain ⟨s,hs⟩:=happrox μ i δ hδ
    exact ⟨s,by unfold near; linarith⟩
  have hjoint (h : G) (i : Fin (2*N+2)) : ∃ s,near i s ∧ near i ((g h).symm s) := by
    obtain ⟨s,hs⟩:=happrox (mix μ h) i δ hδ
    rw [hmix] at hs
    have hu:=hmixαupper h i
    have h1:=hle μ i s
    have h2:=hle μ i ((g h).symm s)
    exact ⟨s,by unfold near; constructor <;> linarith⟩
  have horder (i j : Fin (2*N+2)) (hij : i<j) (s u : S)
      (hs : f μ (t i) s≤α μ i+8*δ) (hu : f μ (t j) u≤α μ j+8*δ) : u≤s := by
    by_contra hn
    have hlt : s⊓u<u := lt_of_le_of_ne inf_le_right (by intro he; exact hn (he ▸ inf_le_left))
    have hheight1 : (height (s⊓u):ℝ)+1≤(height u:ℝ) := by
      exact_mod_cast (show height (s⊓u)+1≤height u by have := hheight _ _ hlt; omega)
    have hgap1:=hgap i j hij
    have hpos : 0≤t j-t i := by linarith
    have hm := mul_le_mul_of_nonneg_left hheight1 hpos
    have hsl:=hslope μ i j (s⊓u) u
    have hsub1:=hsub μ i s u
    have hlow:=hle μ j (s⊓u)
    have hlow2:=hle μ i (s⊔u)
    nlinarith [hm]
  by_contra hn
  have htwo (i : Fin (2*N+2)) : ∃ s u,near i s ∧ near i u ∧ s≠u := by
    obtain ⟨s,hs⟩:=hex i
    by_contra hn2
    have hunique (u : S) (hu : near i u) : u=s := by
      by_contra hne
      exact hn2 ⟨u,s,hu,hs,hne⟩
    apply hn
    refine ⟨μ,i,s,?_,?_⟩
    · intro h
      obtain ⟨u,hu,hu'⟩:=hjoint h i
      have he:=hunique u hu
      have he':=(hunique ((g h).symm u) hu')
      calc
        g h s=g h ((g h).symm u) := congrArg (g h) he'.symm
        _=s := ((g h).apply_symm_apply u).trans he
    · intro u
      have h1:=hle μ i u
      unfold near at hs
      linarith
  choose a b ha hb hab using htwo
  let p (i : Fin (2*N+2)):=a i⊓b i
  let q (i : Fin (2*N+2)):=a i⊔b i
  have hpq (i : Fin (2*N+2)) : p i<q i := by
    apply lt_of_le_of_ne (inf_le_left.trans le_sup_left)
    intro he
    have h1 : a i≤b i := by
      calc
        a i≤q i:=le_sup_left
        _=p i:=he.symm
        _≤b i:=inf_le_right
    have h2 : b i≤a i := by
      calc
        b i≤q i:=le_sup_right
        _=p i:=he.symm
        _≤a i:=inf_le_left
    exact hab i (le_antisymm h1 h2)
  have hn8 (i : Fin (2*N+2)) : f μ (t i) (p i)≤α μ i+8*δ ∧
      f μ (t i) (q i)≤α μ i+8*δ := by
    have hh:=hsub μ i (a i) (b i)
    have h1:=ha i
    have h2:=hb i
    unfold near at h1 h2
    have hl1:=hle μ i (p i)
    have hl2:=hle μ i (q i)
    change f μ (t i) (p i)+f μ (t i) (q i)≤_ at hh
    constructor <;> linarith
  have hmono (i j : Fin (2*N+2)) (hij : i<j) : height (p j)<height (p i) := by
    have hle' := horder i j hij (p i) (q j) (hn8 i).1 (hn8 j).2
    exact hheight _ _ (lt_of_lt_of_le (hpq j) hle')
  have hbnd (i : Fin (2*N+2)) : -(N:ℤ)≤height (p i) ∧ height (p i)≤(N:ℤ) := by
    apply hbounded μ i
    have h1:=(hn8 i).1
    have h2:=hαR μ i
    linarith
  let emb : Fin (2*N+2)→Fin (2*N+1) := fun i=>
    ⟨(height (p i)+(N:ℤ)).toNat,by have h:=hbnd i; omega⟩
  have hinj : Function.Injective emb := by
    intro i j he
    have hv:=congrArg Fin.val he
    change (height (p i)+(N:ℤ)).toNat=(height (p j)+(N:ℤ)).toNat at hv
    have hi:=hbnd i
    have hj:=hbnd j
    rcases lt_trichotomy i j with h|h|h
    · have hh:=hmono i j h; omega
    · exact h
    · have hh:=hmono j i h; omega
  have hc:=Fintype.card_le_of_injective emb hinj
  simp only [Fintype.card_fin] at hc
  omega
end DotExplore.SingleOrbit

end
