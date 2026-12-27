module
public import MultiOrbit.MultiOrbitFirstOrder

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V X G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- Uniform integer rounding for the original strict single-orbit window:
an upper cross distance m≤k improves the reverse bound to k*m;
a lower cross distance n≤k improves the forward bound to n+1. -/
theorem directed_window_round (k m n a b : ℕ) (hk : 1≤k) (hm : m≤k) (hn : n≤k)
    (l ε : ℝ) (hl : 0<l) (hε : 0≤ε)
    (hlo : (k:ℝ)+ε<l*((k:ℝ)^2+1))
    (hhi : l+ε<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1))
    (hup : l*(b:ℝ)≤(m:ℝ)+ε) (hdown : (1-l)*(a:ℝ)≤(n:ℝ)+ε) :
    b≤k*m ∧ a≤n+1 := by
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hmR : (m:ℝ)≤k := by exact_mod_cast hm
  have hnR : (n:ℝ)≤k := by exact_mod_cast hn
  have hD : 0<(k:ℝ)^2+(k:ℝ)+1 := by positivity
  have h1 : l<1 := by
    have hh : ((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)<1 := (div_lt_iff₀ hD).mpr (by nlinarith)
    linarith
  have hlk : l*k<1 := by
    have hlt : l<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1) := by linarith
    have hh := mul_lt_mul_of_pos_right hlt (show 0<(k:ℝ) by positivity)
    have hf : ((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)*k<1 := by
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ hD).mpr (by nlinarith)
    linarith
  have h2 : (l+ε)*((k:ℝ)+2)<2 := by
    have hh:=mul_lt_mul_of_pos_right hhi (show 0<(k:ℝ)+2 by positivity)
    have hf : ((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1)*((k:ℝ)+2)≤2 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hD).mpr
      nlinarith [mul_nonneg (show 0≤(k:ℝ)-1 by linarith) (show 0≤(k:ℝ) by positivity)]
    linarith
  constructor
  · by_contra! hx
    have hb : (k:ℝ)*(m:ℝ)+1≤b := by exact_mod_cast (show k*m+1≤b by omega)
    have hmul := mul_le_mul_of_nonneg_left hb hl.le
    have hnon := mul_nonneg (show 0≤1-l*k from sub_nonneg.mpr hlk.le) (show 0≤(k:ℝ)-(m:ℝ) by linarith)
    nlinarith
  · by_contra! hx
    have ha : (n:ℝ)+2≤a := by exact_mod_cast (show n+2≤a by omega)
    have hmul := mul_le_mul_of_nonneg_left ha (show 0≤1-l by linarith)
    have hn' := mul_le_mul_of_nonneg_left (show (n:ℝ)+2≤(k:ℝ)+2 by linarith) hl.le
    have hε' := mul_nonneg hε (show 0≤(k:ℝ)+1 by positivity)
    nlinarith

/-- A distinguished actual orbit can witness all members, including
other orbits and heights, if each outside member has strict inward
ordered cross slack. No irreducibility or ambient dimension restriction. -/
theorem distinguished_orbit_quadratic
    (ρ : G→* (V≃ₗ[K]V)) (B : X→Submodule K V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (ρ g).toLinearMap=B (π g x))
    (x0 : X) (k : ℕ)
    (hf : ∀ x y,relFinite (B x) (B y))
    (hd : ∀ x y,relDist (B x) (B y)≤k)
    (hsep : ∀ x,(∃ g,(B x0).map (ρ g).toLinearMap=B x) ∨
      ∀ g,relDist ((B x0).map (ρ g).toLinearMap) (B x)<k) :
    ∃ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧
        relDist H (B x)≤k ∧ relDist (B x) H≤k^2 := by
  classical
  by_cases hk : k=0
  · subst k
    have he (x : X) : B x=B x0 := le_antisymm
      (relDist_zero_le _ _ (hf x x0) (by have:=hd x x0; omega))
      (relDist_zero_le _ _ (hf x0 x) (by have:=hd x0 x; omega))
    refine ⟨B x0,fun g=>(hm g x0).trans (he _),fun x=>?_⟩
    exact ⟨hf x0 x,hf x x0,hd x0 x,by simpa using hd x x0⟩
  let W (g : G):=(B x0).map (ρ g).toLinearMap
  let σ (g : G):=Equiv.mulLeft g
  have hW (g : G) : W g=B (π g x0) := hm g x0
  have hW1 : W 1=B x0 := by unfold W; rw [map_one]; simp
  have hmap (g x : G) : (W x).map (ρ g).toLinearMap=W (σ g x) := by
    unfold W σ
    change ((B x0).map (ρ x).toLinearMap).map (ρ g).toLinearMap=(B x0).map (ρ (g*x)).toLinearMap
    rw [←Submodule.map_comp,map_mul]
    rfl
  have hfW (g h : G) : relFinite (W g) (W h) := by rw [hW,hW]; exact hf _ _
  have hdW (g h : G) : relDist (W g) (W h)≤k := by rw [hW,hW]; exact hd _ _
  obtain ⟨N,s,p,l,ε,H,hp,hnorm,hl,hε,hInv,hCH,hnear,hlo,hhi⟩:=
    orbit_certificate_exists W ρ σ hmap k (by omega) hfW hdW
  have hH (x : X) : commensurable H (B x) := by
    apply commens_trans (show commensurable H (W 1) from hCH 1)
    rw [hW1]
    exact ⟨hf x0 x,hf x x0⟩
  let a:=relDist H (B x0)
  have ha (g : G) : relDist H (W g)=a := by
    change relDist H ((B x0).map (ρ g).toLinearMap)=a
    rw [←hInv g,relDist_equiv_map]
  let C : Fin N→Submodule K V := W ∘ s
  refine ⟨H,hInv,fun x=>⟨(hH x).1,(hH x).2,?_⟩⟩
  rcases hsep x with ⟨g,hg⟩|hslack
  · have hx : relDist H (B x)=a := by rw [←hg]; exact ha g
    have hfinite : ∀ P Q : Submodule K V,
      (P=H ∨ P=B x ∨ ∃ i,P=C i)→
      (Q=H ∨ Q=B x ∨ ∃ i,Q=C i)→ relFinite P Q := by
      intro P Q hP hQ
      rcases hP with rfl|rfl|⟨i,rfl⟩ <;> rcases hQ with rfl|rfl|⟨j,rfl⟩
      · exact relFinite_of_le le_rfl
      · exact (hH x).1
      · exact (hCH (s j)).1
      · exact (hH x).2
      · exact hf x x
      · change relFinite (B x) (W (s j))
        rw [hW]; exact hf _ _
      · exact (hCH (s i)).2
      · change relFinite (W (s i)) (B x)
        rw [hW]; exact hf _ _
      · exact hfW (s i) (s j)
    have hh := relative_near_bounds C p l ε hp hnorm hl hε H (B x) a k (by omega)
      hfinite (fun i=>ha (s i)) hx (fun i j=>hdW (s i) (s j))
      (fun i=>by change relDist (B x) (W (s i))≤k; rw [hW]; exact hd _ _) hnear hlo hhi
    exact hh
  · have hup (i : Fin N) : relDist (B x) (C i)≤k := by
      change relDist (B x) (W (s i))≤k
      rw [hW]; exact hd _ _
    have hdown (i : Fin N) : relDist (C i) (B x)≤k-1 := by
      have hh:=hslack (s i)
      change relDist (W (s i)) (B x)<k at hh
      change relDist (W (s i)) (B x)≤k-1
      omega
    have hHC (i : Fin N) : commensurable (C i) H := ⟨(hCH (s i)).2,(hCH (s i)).1⟩
    have hCX (i : Fin N) : commensurable (C i) (B x) := by
      change commensurable (W (s i)) (B x)
      rw [hW]
      exact ⟨hf _ _,hf _ _⟩
    have hh:=relative_near_directed_bounds C p l ε hp hnorm H (B x) (hH x) hHC hCX
      k (k-1) hup hdown hnear
    have hr:=directed_window_round k k (k-1) (relDist H (B x)) (relDist (B x) H)
      (by omega) le_rfl (Nat.sub_le _ _) l ε hl hε hlo hhi hh.1 hh.2
    exact ⟨by omega,by simpa [pow_two] using hr.1⟩

/-- A single orbit in the lowest relative-height stratum is sufficient:
other strata have an integer-directed cross gap by equivariance.
This condition is expressed directly by the ordered anchor distances. -/
theorem minimal_height_orbit_quadratic
    (ρ : G→* (V≃ₗ[K]V)) (B : X→Submodule K V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (ρ g).toLinearMap=B (π g x))
    (x0 : X) (k : ℕ)
    (hf : ∀ x y,relFinite (B x) (B y))
    (hd : ∀ x y,relDist (B x) (B y)≤k)
    (hmin : ∀ x,(∃ g,(B x0).map (ρ g).toLinearMap=B x) ∨
      relDist (B x0) (B x)<relDist (B x) (B x0)) :
    ∃ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧
        relDist H (B x)≤k ∧ relDist (B x) H≤k^2 := by
  classical
  apply distinguished_orbit_quadratic ρ B π hm x0 k hf hd
  intro x
  by_cases he : ∃ g,(B x0).map (ρ g).toLinearMap=B x
  · exact Or.inl he
  · right
    intro g
    let y:=π g⁻¹ x
    have hy : (B x).map (ρ g⁻¹).toLinearMap=B y := hm _ _
    have hyg : (B y).map (ρ g).toLinearMap=B x := by
      rw [←hy,←Submodule.map_comp,←show (ρ (g*g⁻¹)).toLinearMap=
        (ρ g).toLinearMap.comp (ρ g⁻¹).toLinearMap by rw [map_mul]; rfl]
      rw [mul_inv_cancel,map_one]
      simp
    have hn : ¬∃ h,(B x0).map (ρ h).toLinearMap=B y := by
      rintro ⟨h,hh⟩
      apply he
      refine ⟨g*h,?_⟩
      rw [map_mul]
      change (B x0).map ((ρ g).toLinearMap.comp (ρ h).toLinearMap)=_
      rw [Submodule.map_comp,hh,hyg]
    have hm' := (hmin y).resolve_left hn
    have hA : ((B x0).map (ρ g).toLinearMap).map (ρ g⁻¹).toLinearMap=B x0 := by
      rw [←Submodule.map_comp,←show (ρ (g⁻¹*g)).toLinearMap=
        (ρ g⁻¹).toLinearMap.comp (ρ g).toLinearMap by rw [map_mul]; rfl]
      rw [inv_mul_cancel,map_one]
      simp
    rw [←relDist_equiv_map (ρ g⁻¹),hA,hy]
    exact hm'.trans_le (hd y x0)

end DotExplore.MultiOrbit

end
