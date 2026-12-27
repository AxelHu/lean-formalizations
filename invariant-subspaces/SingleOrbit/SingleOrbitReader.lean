module
public import SingleOrbit.SingleOrbitFinite
public import SingleOrbit.SingleOrbitTransport

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.SingleOrbit
variable {K V X G : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem relDist_equiv_map (e : V≃ₗ[K]V) (A B : Submodule K V) :
    relDist (A.map e.toLinearMap) (B.map e.toLinearMap)=relDist A B :=
  relDist_map _ _ _ (by rw [LinearMap.ker_eq_bot.mpr e.injective]; exact bot_le)

theorem relDist_zero_le (A B : Submodule K V) (hf : relFinite A B)
    (hd : relDist A B=0) : A≤B := by
  have hfinite : FiniteDimensional K (A.map B.mkQ) := hf
  have hbot : A.map B.mkQ=⊥ := Submodule.finrank_eq_zero.mp hd
  have he : A≤LinearMap.ker B.mkQ := by
    change A≤(⊥ : Submodule K (V⧸B)).comap B.mkQ
    exact Submodule.map_le_iff_le_comap.mp (le_of_eq hbot)
  rwa [Submodule.ker_mkQ] at he

/-- Exact interface for the only external existence lemma needed.
No topology or amenability; X and V may both be infinite. The
finitely-supported law is a finite list with real weights. -/
def OrbitCertificate (B : X→Submodule K V) (T : G→V≃ₗ[K]V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (b : Fin n→X) (p : Fin n→ℝ) (l ε : ℝ) (H : Submodule K V),
    (∀ i,0≤p i) ∧ (∑ i,p i=1) ∧ 0<l ∧ 0≤ε ∧
    (∀ g,H.map (T g).toLinearMap=H) ∧
    (∀ x,relFinite H (B x) ∧ relFinite (B x) H) ∧
    (∀ S : Submodule K V,relFinite S H→ relFinite H S→
      relLoss (B ∘ b) p l H≤relLoss (B ∘ b) p l S+ε) ∧
    ((k:ℝ)+ε<l*((k:ℝ)^2+1)) ∧
    (l+ε<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1))

/-- A single real orbit under arbitrary linear equivalences, from
the explicit near-minimizer certificate. The k=0 case needs none.
All output distances are simultaneously finite and bounded. -/
theorem arbitrary_single_orbit_bounds_of_certificate [Nonempty X]
    (B : X→Submodule K V) (T : G→V≃ₗ[K]V) (π : G→Equiv.Perm X)
    (hm : ∀ g x,(B x).map (T g).toLinearMap=B (π g x))
    (htrans : ∀ x y,∃ g,π g x=y)
    (k : ℕ) (hf : ∀ x y,relFinite (B x) (B y))
    (hpair : ∀ x y,relDist (B x) (B y)≤k)
    (hcert : 1≤k→ OrbitCertificate B T k) :
    ∃ H : Submodule K V,(∀ g,H.map (T g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧
        relDist H (B x)≤k ∧ relDist (B x) H≤k^2 := by
  classical
  let x0 : X:=Classical.choice inferInstance
  by_cases hk : k=0
  · subst k
    have he (x : X) : B x=B x0 := le_antisymm
      (relDist_zero_le _ _ (hf x x0) (by have := hpair x x0; omega))
      (relDist_zero_le _ _ (hf x0 x) (by have := hpair x0 x; omega))
    refine ⟨B x0,fun g=>(hm g x0).trans (he _),fun x=>?_⟩
    exact ⟨hf x0 x,hf x x0,hpair x0 x,by simpa using hpair x x0⟩
  obtain ⟨n,b,p,l,ε,H,hp,hnorm,hl,hε,hInv,hc,hnear,hlo,hhi⟩ := hcert (by omega)
  let a:=relDist H (B x0)
  have ha (x : X) : relDist H (B x)=a := by
    obtain ⟨g,hg⟩ := htrans x0 x
    rw [←hg,←hm g x0,←hInv g,relDist_equiv_map]
  refine ⟨H,hInv,fun x=>⟨(hc x).1,(hc x).2,?_⟩⟩
  have hfinite : ∀ U W : Submodule K V,
      (U=H ∨ U=B x ∨ ∃ i,U=(B ∘ b) i)→
      (W=H ∨ W=B x ∨ ∃ i,W=(B ∘ b) i)→ relFinite U W := by
    intro U W hU hW
    rcases hU with rfl|rfl|⟨i,rfl⟩ <;> rcases hW with rfl|rfl|⟨j,rfl⟩
    · unfold relFinite
      rw [Submodule.mkQ_map_self]
      infer_instance
    · exact (hc x).1
    · exact (hc (b j)).1
    · exact (hc x).2
    · exact hf x x
    · exact hf x (b j)
    · exact (hc (b i)).2
    · exact hf (b i) x
    · exact hf (b i) (b j)
  exact relative_near_bounds (B ∘ b) p l ε hp hnorm hl hε H (B x) a k (by omega)
    hfinite (fun i=>ha (b i)) (ha x) (fun i j=>hpair (b i) (b j))
    (fun i=>hpair x (b i)) hnear hlo hhi

end DotExplore.SingleOrbit

end
