module
public import MultiOrbit.MultiOrbitGeneral

@[expose] public section

namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

/-- Set-family form of the sharp asymmetric quadratic estimate. It needs
only closure of the family under the actual group maps, not a supplied
action on an external family index. -/
theorem group_multi_orbit_quadratic_set
    (ρ : G→* (V≃ₗ[K]V)) (F : Set (Submodule K V))
    (hF : F.Nonempty)
    (hm : ∀ g A,A∈F→ A.map (ρ g).toLinearMap∈F)
    (k : ℕ) (hf : ∀ A∈F,∀ B∈F,relFinite A B)
    (hd : ∀ A∈F,∀ B∈F,relDist A B≤k) :
    ∃ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H) ∧
      ∀ A∈F,relFinite H A ∧ relFinite A H ∧ relDist H A≤k ∧ relDist A H≤k^2 := by
  classical
  let X:=↥F
  let : Nonempty X:=hF.to_subtype
  let B (x : X):=x.val
  let move (g : G) (x : X):X:=⟨x.val.map (ρ g).toLinearMap,hm g x x.property⟩
  have hinv (g : G) (x : X) : move g⁻¹ (move g x)=x := by
    apply Subtype.ext
    change (x.val.map (ρ g).toLinearMap).map (ρ g⁻¹).toLinearMap=x.val
    rw [←Submodule.map_comp,←show (ρ (g⁻¹*g)).toLinearMap=
      (ρ g⁻¹).toLinearMap.comp (ρ g).toLinearMap by rw [map_mul]; rfl,inv_mul_cancel,map_one]
    simp
  let π (g : G) : Equiv.Perm X :=
    { toFun:=move g
      invFun:=move g⁻¹
      left_inv:=hinv g
      right_inv:=fun x=>by simpa only [inv_inv] using hinv g⁻¹ x }
  obtain ⟨H,hH,hbounds⟩:=group_multi_orbit_quadratic ρ B π (fun _ _=>rfl)
    k (fun x y=>hf x x.property y y.property) (fun x y=>hd x x.property y y.property)
  exact ⟨H,hH,fun A hA=>hbounds ⟨A,hA⟩⟩

/-- An arbitrary indexed family may repeat the same subspace. Merely
requiring a matching index for each translated member suffices. -/
theorem group_multi_orbit_quadratic_closed {X : Type*} [Nonempty X]
    (ρ : G→* (V≃ₗ[K]V)) (B : X→Submodule K V)
    (hm : ∀ g x,∃ y,(B x).map (ρ g).toLinearMap=B y)
    (k : ℕ) (hf : ∀ x y,relFinite (B x) (B y))
    (hd : ∀ x y,relDist (B x) (B y)≤k) :
    ∃ H : Submodule K V,(∀ g,H.map (ρ g).toLinearMap=H) ∧
      ∀ x,relFinite H (B x) ∧ relFinite (B x) H ∧ relDist H (B x)≤k ∧ relDist (B x) H≤k^2 := by
  classical
  obtain ⟨H,hH,hbounds⟩:=group_multi_orbit_quadratic_set ρ (Set.range B)
    ⟨B (Classical.choice inferInstance),⟨_,rfl⟩⟩
    (fun g A hA=>by
      obtain ⟨x,rfl⟩:=hA
      obtain ⟨y,hy⟩:=hm g x
      exact ⟨y,hy.symm⟩)
    k
    (fun A hA C hC=>by obtain ⟨a,rfl⟩:=hA; obtain ⟨c,rfl⟩:=hC; exact hf a c)
    (fun A hA C hC=>by obtain ⟨a,rfl⟩:=hA; obtain ⟨c,rfl⟩:=hC; exact hd a c)
  exact ⟨H,hH,fun x=>hbounds (B x) ⟨x,rfl⟩⟩

end DotExplore.MultiOrbit

end
