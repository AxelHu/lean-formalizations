module
public import MultiOrbit.MultiOrbitMinimax

@[expose] public section

open Module
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem height_modular (A U W : Submodule K V)
    (hAU : commensurable A U) (hAW : commensurable A W) (hUW : commensurable U W) :
    relativeHeight A (U⊓W)+relativeHeight A (U⊔W)=relativeHeight A U+relativeHeight A W := by
  let C:=A⊓U⊓W
  obtain ⟨fa,fu,fw⟩:=common_triple A U W hAU hAW hUW
  have ha : C≤A := inf_le_left.trans inf_le_left
  have hu : C≤U := inf_le_left.trans inf_le_right
  have hw : C≤W := inf_le_right
  have hi : C≤U⊓W := le_inf hu hw
  have hs : C≤U⊔W := hu.trans le_sup_left
  have fi : relFinite (U⊓W) C := relFinite_mono_left inf_le_left fu
  have fs : relFinite (U⊔W) C := relFinite_sup_left fu fw
  have hr (X : Submodule K V) (hCX : C≤X) (hfx : relFinite X C) :
      relativeHeight A X=(localRank C X:ℤ)-(localRank C A:ℤ) := by
    have h1:=localRank_distance C X A ha hfx
    have h2:=localRank_distance C A X hCX fa
    rw [inf_comm A X] at h2
    unfold relativeHeight
    omega
  rw [hr _ hi fi,hr _ hs fs,hr _ hu fu,hr _ hw fw]
  have hm:=localRank_modular C U W hw fu fw
  omega

theorem height_square_gain (A U W : Submodule K V)
    (hAU : commensurable A U) (hAW : commensurable A W) (hUW : commensurable U W)
    (hu : ¬U≤W) (hw : ¬W≤U) :
    (relativeHeight A U)^2+(relativeHeight A W)^2<
    (relativeHeight A (U⊓W))^2+(relativeHeight A (U⊔W))^2 := by
  have hmod:=height_modular A U W hAU hAW hUW
  have hi:=commens_inf_left hUW
  have hAI:=commens_trans hAU ⟨hi.2,hi.1⟩
  have hIU : U⊓W<U := lt_of_le_of_ne inf_le_left (fun h=>hu (h ▸ inf_le_right))
  have hIW : U⊓W<W := lt_of_le_of_ne inf_le_right (fun h=>hw (h ▸ inf_le_left))
  have h1:=relativeHeight_strict A (U⊓W) U hAI hAU hi hIU
  have h2:=relativeHeight_strict A (U⊓W) W hAI hAW (commens_trans hi hUW) hIW
  let a:=relativeHeight A U
  let b:=relativeHeight A W
  let c:=relativeHeight A (U⊓W)
  let d:=relativeHeight A (U⊔W)
  change c+d=a+b at hmod
  change c<a at h1
  change c<b at h2
  change a^2+b^2<c^2+d^2
  have hp:=mul_pos (show 0<a-c by omega) (show 0<b-c by omega)
  have hh : d=a+b-c := by omega
  rw [hh]
  nlinarith

variable {G : Type*} [Group G]

theorem bounded_height_invariant (ρ : G→* (V≃ₗ[K]V)) (A : Submodule K V)
    (k : ℕ) (hf : ∀ g,commensurable A (A.map (ρ g).toLinearMap))
    (hd : ∀ g,relDist A (A.map (ρ g).toLinearMap)≤k ∧
      relDist (A.map (ρ g).toLinearMap) A≤k)
    (X : Submodule K V) (hAX : commensurable A X) (g : G) :
    relativeHeight A (X.map (ρ g).toLinearMap)=relativeHeight A X := by
  let f (g : G):=relativeHeight A (A.map (ρ g).toLinearMap)
  have htrans (g : G) (Y : Submodule K V) (hAY : commensurable A Y) :
      relativeHeight A (Y.map (ρ g).toLinearMap)=relativeHeight A Y+f g := by
    have hGY : commensurable (A.map (ρ g).toLinearMap) (Y.map (ρ g).toLinearMap) := by
      constructor
      · exact (relFinite_map _ _ _ (by rw [LinearMap.ker_eq_bot.mpr (ρ g).injective]; exact bot_le)).mpr hAY.1
      · exact (relFinite_map _ _ _ (by rw [LinearMap.ker_eq_bot.mpr (ρ g).injective]; exact bot_le)).mpr hAY.2
    have hAGY:=commens_trans (hf g) hGY
    have hh:=relativeHeight_diff A (Y.map (ρ g).toLinearMap) (A.map (ρ g).toLinearMap)
      hAGY (hf g) ⟨hGY.2,hGY.1⟩
    rw [relDist_equiv_map,relDist_equiv_map] at hh
    unfold f relativeHeight at *
    omega
  have hmul (g h : G) : f (g*h)=f h+f g := by
    unfold f
    rw [map_mul]
    change relativeHeight A (A.map ((ρ g).toLinearMap.comp (ρ h).toLinearMap))=_
    rw [Submodule.map_comp]
    exact htrans g _ (hf h)
  have hpow (n : ℕ) : f (g^n)=(n:ℤ)*f g := by
    induction n with
    | zero =>
      simp [f,relativeHeight]
    | succ n ih =>
      rw [pow_succ,hmul,ih,Nat.cast_succ]
      ring
  have hb (g : G) : -(k:ℤ)≤f g ∧ f g≤(k:ℤ) := by
    have hh:=hd g
    unfold f relativeHeight
    omega
  have h0 : f g=0 := by
    by_contra hne
    have hh:=hb (g^(k+1))
    rw [hpow,Nat.cast_add,Nat.cast_one] at hh
    rcases lt_or_gt_of_ne hne with hneg|hpos
    · have h:=mul_le_mul_of_nonneg_left (show f g≤-1 by omega) (show 0≤(k:ℤ)+1 by positivity)
      omega
    · have h:=mul_le_mul_of_nonneg_left (show 1≤f g by omega) (show 0≤(k:ℤ)+1 by positivity)
      omega
  rw [htrans g X hAX,h0,add_zero]

end DotExplore.MultiOrbit

end
