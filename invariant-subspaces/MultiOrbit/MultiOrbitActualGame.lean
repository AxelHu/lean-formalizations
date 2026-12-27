module
public import MultiOrbit.MultiOrbitGameProfiles

@[expose] public section

open Module
open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I] [Nonempty I]

/-- All the finitely many genuine tests are within k of the anchor;
a uniformly remote candidate is dominated by the anchor simultaneously. -/
theorem actual_game_finite_saddle
    (A : Submodule K V) (B : I→Submodule K V) (k : ℕ)
    (hf : ∀ i,commensurable A (B i))
    (hd : ∀ i,relDist A (B i)≤k ∧ relDist (B i) A≤k)
    (l : ℝ) (hl : 0<l) (hl1 : l<1) :
    ∃ (p : I→ℝ) (n : ℕ) (H : Fin n→commensLattice A) (q : Fin n→ℝ) (α : ℝ),
      (∀ i,0≤p i) ∧ (∑ i,p i=1) ∧
      (∀ j,0≤q j) ∧ (∑ j,q j=1) ∧
      (∀ X : commensLattice A,α≤∑ i,p i*relCost (B i) X (1-l)) ∧
      (∀ i,∑ j,q j*relCost (B i) (H j) (1-l)≤α) := by
  classical
  let S:=↥(commensLattice A)
  let A' : S:=⟨A,relFinite_of_le le_rfl,relFinite_of_le le_rfl⟩
  let : Nonempty S:=⟨A'⟩
  let f (i : I) (X : S):=relCost (B i) X (1-l)
  obtain ⟨R,hR⟩:=exists_nat_gt ((k:ℝ)/l+(k:ℝ)/(1-l)+k)
  have hR1 : (k:ℝ)<l*((R:ℝ)-k) := by
    have h0 : 0≤(k:ℝ)/(1-l) := by positivity
    have hh : (k:ℝ)/l<(R:ℝ)-k := by linarith
    have ht:=(div_lt_iff₀ hl).mp hh
    linarith
  have hR2 : (k:ℝ)<(1-l)*((R:ℝ)-k) := by
    have h0 : 0≤(k:ℝ)/l := by positivity
    have hh : (k:ℝ)/(1-l)<(R:ℝ)-k := by linarith
    have ht:=(div_lt_iff₀ (show 0<1-l by linarith)).mp hh
    linarith
  let D : Set S:={X | relDist (X : Submodule K V) A≤R ∧ relDist A X≤R}
  have hD : ∀ X : S,∃ Y∈D,∀ i,f i Y≤f i X := by
    intro X
    by_cases hh : X∈D
    · exact ⟨X,hh,fun _=>le_rfl⟩
    · refine ⟨A',⟨by simp [A',relDist_of_le_zero le_rfl],by simp [A',relDist_of_le_zero le_rfl]⟩,fun i=>?_⟩
      have hx : commensurable (X : Submodule K V) A := X.property
      have hxb:=commens_trans hx (hf i)
      have hA : f i A'≤k := by
        have d1 : (relDist A (B i):ℝ)≤k := by exact_mod_cast (hd i).1
        have d2 : (relDist (B i) A:ℝ)≤k := by exact_mod_cast (hd i).2
        unfold f relCost
        change (1-(1-l))*(relDist (B i) A:ℝ)+(1-l)*(relDist A (B i):ℝ)≤k
        nlinarith [mul_le_mul_of_nonneg_left d1 (show 0≤1-l by linarith),
          mul_le_mul_of_nonneg_left d2 hl.le]
      apply hA.trans
      change ¬(relDist (X : Submodule K V) A≤R ∧ relDist A X≤R) at hh
      by_cases hxa : relDist (X : Submodule K V) A≤R
      · have haX : R<relDist A X := by omega
        have htri:=(relFinite_triangle (hf i).1 hxb.2).2
        have hr : (R:ℝ)<relDist A X := by exact_mod_cast haX
        have ht : (relDist A X:ℝ)≤(k:ℝ)+relDist (B i) X := by
          have hnat : relDist A X≤k+relDist (B i) X := htri.trans (Nat.add_le_add_right (hd i).1 _)
          exact_mod_cast hnat
        have hm := mul_le_mul_of_nonneg_left (show (R:ℝ)-k≤relDist (B i) X by linarith) hl.le
        unfold f relCost
        nlinarith [mul_nonneg (show 0≤1-l by linarith) (show 0≤(relDist (X:Submodule K V) (B i):ℝ) by positivity)]
      · have hxA : R<relDist (X : Submodule K V) A := by omega
        have htri:=(relFinite_triangle hxb.1 (hf i).2).2
        have hr : (R:ℝ)<relDist (X:Submodule K V) A := by exact_mod_cast hxA
        have ht : (relDist (X:Submodule K V) A:ℝ)≤(relDist (X:Submodule K V) (B i):ℝ)+k := by
          have hnat : relDist (X:Submodule K V) A≤relDist (X:Submodule K V) (B i)+k :=
            htri.trans (Nat.add_le_add_left (hd i).2 _)
          exact_mod_cast hnat
        have hm:=mul_le_mul_of_nonneg_left (show (R:ℝ)-k≤relDist (X:Submodule K V) (B i) by linarith)
          (show 0≤1-l by linarith)
        unfold f relCost
        nlinarith [mul_nonneg hl.le (show 0≤(relDist (B i) X:ℝ) by positivity)]
  have hfin : ((fun X i=>f i X) '' D).Finite := by
    let Z:=I→(Fin (R+k+1)×Fin (R+k+1))
    let g (z : Z) (i : I):=l*((z i).1.val:ℝ)+(1-l)*((z i).2.val:ℝ)
    apply (Set.finite_range g).subset
    rintro _ ⟨X,hX,rfl⟩
    have hx : commensurable (X : Submodule K V) A := X.property
    have hd1 (i : I) : relDist (B i) X≤R+k := by
      have hh:=(relFinite_triangle (hf i).2 hx.2).2
      exact hh.trans (by have h1:=(hd i).2; have h2:=hX.2; omega)
    have hd2 (i : I) : relDist (X:Submodule K V) (B i)≤R+k := by
      have hh:=(relFinite_triangle hx.1 (hf i).1).2
      exact hh.trans (Nat.add_le_add hX.1 (hd i).1)
    let z : Z:=fun i=>(⟨relDist (B i) X,by have :=hd1 i; omega⟩,
      ⟨relDist (X:Submodule K V) (B i),by have :=hd2 i; omega⟩)
    refine ⟨z,funext fun i=>?_⟩
    unfold g z f relCost
    ring
  exact finite_profile_saddle f D hD hfin

end DotExplore.MultiOrbit

end
