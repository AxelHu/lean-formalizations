module
public import MultiOrbit.MultiOrbitDistinguished
public import MultiOrbit.MultiOrbitClique

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.MultiOrbit
open DotExplore.SingleOrbit
variable {K V X I J : Type*} [Field K] [AddCommGroup V] [Module K V]
 [Fintype I] [Fintype J]

/-- The equal-height minimax chain reader: dual optimality forces constant
maximal inward rank on all positive dual support if the minimum primal
member fails, contradicting the already proved actual fractional bound. -/
theorem minimax_chain_bounds
    (B : X→Submodule K V) (s : I→X) (H : J→Submodule K V) (j0 : J)
    (p : I→ℝ) (q : J→ℝ) (l α : ℝ) (k : ℕ) (hk : 1≤k)
    (hp : ∀ i,0<p i) (hnp : ∑ i,p i=1)
    (hq : ∀ j,0<q j) (hnq : ∑ j,q j=1)
    (hl : 0<l) (hlo : (k:ℝ)<l*((k:ℝ)^2+1))
    (hhi : l<((k:ℝ)+1)/((k:ℝ)^2+(k:ℝ)+1))
    (hf : ∀ x y,commensurable (B x) (B y))
    (hd : ∀ x y,relDist (B x) (B y)≤k)
    (hc : ∀ j x,commensurable (H j) (B x))
    (hheight : ∀ i x,relDist (B (s i)) (B x)≤relDist (B x) (B (s i)))
    (hheight_same : ∀ i i',relDist (B (s i)) (B (s i'))=relDist (B (s i')) (B (s i)))
    (hmin : ∀ j,H j0≤H j)
    (hnear : ∀ j S,relFinite S (H j)→ relFinite (H j) S→
      relLoss (B∘s) p l (H j)≤relLoss (B∘s) p l S)
    (hvalue : ∀ j,relLoss (B∘s) p l (H j)=α)
    (hmax : ∀ x, (∀ i,relDist (B (s i)) (B x)=relDist (B x) (B (s i)))→
      ∑ j,q j*relCost (B x) (H j) (1-l)≤α) :
    ∀ x,relDist (H j0) (B x)≤k ∧ relDist (B x) (H j0)≤k^2 := by
  classical
  have hn (j : J) (x : X) (m n : ℕ) (hm : m≤k) (hn : n≤k)
      (hu : ∀ i,relDist (B x) (B (s i))≤m)
      (hv : ∀ i,relDist (B (s i)) (B x)≤n) :
      relDist (B x) (H j)≤k*m ∧ relDist (H j) (B x)≤n+1 := by
    have hh:=relative_near_directed_bounds (B∘s) p l 0
      (fun i=>(hp i).le) hnp (H j) (B x) (hc j x)
      (fun i=>⟨(hc j (s i)).2,(hc j (s i)).1⟩)
      (fun i=>hf (s i) x) m n hu hv (fun S h1 h2=>by simpa using hnear j S h1 h2)
    exact directed_window_round k m n _ _ hk hm hn l 0 hl le_rfl
      (by simpa using hlo) (by simpa using hhi) hh.1 hh.2
  have hb (j : J) (x : X) : relDist (B x) (H j)≤k^2 ∧ relDist (H j) (B x)≤k+1 := by
    simpa [pow_two] using hn j x k k le_rfl le_rfl (fun i=>hd x (s i)) (fun i=>hd (s i) x)
  intro x
  refine ⟨?_,(hb j0 x).1⟩
  by_contra! hbad
  have hbad' : ∀ j,relDist (H j) (B x)=k+1 := by
    intro j
    have hm:=relDist_mono_left (hmin j) (hc j x).1
    have h:= (hb j x).2
    omega
  have hequal (i : I) : relDist (B (s i)) (B x)=relDist (B x) (B (s i)) := by
    by_contra hne
    -- Equal heights for all sampled members; a strict gap for one is a gap for all.
    have hstrict (i' : I) : relDist (B (s i')) (B x)<relDist (B x) (B (s i')) := by
      have h1:=relativeHeight_diff (B x) (B (s i)) (B (s i')) (hf x (s i)) (hf x (s i')) (hf (s i) (s i'))
      unfold relativeHeight at h1
      have h2:=hheight_same i i'
      have h3:=hheight i x
      omega
    have hh:=hn j0 x k (k-1) le_rfl (Nat.sub_le _ _) (fun i=>hd x (s i))
      (fun i=>by have h1:=hstrict i; have h2:=hd x (s i); omega)
    omega
  have hcost (i : I) (j : J) :
      relCost (B x) (H j) (1-l)-relCost (B (s i)) (H j) (1-l)=
      (relDist (H j) (B x):ℝ)-(relDist (H j) (B (s i)):ℝ) := by
    have hh:=relativeHeight_diff (H j) (B x) (B (s i)) (hc j x) (hc j (s i)) (hf x (s i))
    unfold relativeHeight at hh
    have hi:=hequal i
    have he : (relDist (B x) (H j):ℝ)-(relDist (H j) (B x):ℝ)=
        (relDist (B (s i)) (H j):ℝ)-(relDist (H j) (B (s i)):ℝ) := by
      have hz : (relDist (B x) (H j):ℤ)-(relDist (H j) (B x):ℤ)=
        (relDist (B (s i)) (H j):ℤ)-(relDist (H j) (B (s i)):ℤ) := by omega
      exact_mod_cast hz
    unfold relCost
    nlinarith [congrArg (fun z:ℝ=>l*z) he]
  have hcostle (i : I) (j : J) : relCost (B (s i)) (H j) (1-l)≤relCost (B x) (H j) (1-l) := by
    have h1:=hcost i j
    have h2 : (relDist (H j) (B (s i)):ℝ)≤k+1 := by exact_mod_cast (hb j (s i)).2
    rw [hbad' j,Nat.cast_add,Nat.cast_one] at h1
    linarith
  have hsum (i : I) : ∑ j,q j*relCost (B (s i)) (H j) (1-l)≤
      ∑ j,q j*relCost (B x) (H j) (1-l) :=
    Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hcostle i j) (hq j).le
  have havg : ∑ i,p i*(∑ j,q j*relCost (B (s i)) (H j) (1-l))=α := by
    calc
      _=∑ i,∑ j,q j*(p i*relCost (B (s i)) (H j) (1-l)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=∑ j,q j*(∑ i,p i*relCost (B (s i)) (H j) (1-l)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      _=∑ j,q j*α := by
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        rw [←hvalue j]
        unfold relLoss
        apply Finset.sum_congr rfl
        intro i _
        unfold relCost
        change _=p i*(l*(relDist (B (s i)) (H j):ℝ)+(1-l)*(relDist (H j) (B (s i)):ℝ))
        ring
      _=α := by rw [←Finset.sum_mul,hnq,one_mul]
  have hmass : ∀ i, ∑ j,q j*relCost (B (s i)) (H j) (1-l)=
      ∑ j,q j*relCost (B x) (H j) (1-l) := by
    intro i
    by_contra hne
    have hstrict : ∑ j,q j*relCost (B (s i)) (H j) (1-l)<
        ∑ j,q j*relCost (B x) (H j) (1-l) := lt_of_le_of_ne (hsum i) hne
    have hs : ∑ i,p i*(∑ j,q j*relCost (B (s i)) (H j) (1-l))<
        ∑ i,p i*(∑ j,q j*relCost (B x) (H j) (1-l)) := by
      apply Finset.sum_lt_sum
      · exact fun i _=>mul_le_mul_of_nonneg_left (hsum i) (hp i).le
      · exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left hstrict (hp i)⟩
    rw [havg,←Finset.sum_mul,hnp,one_mul] at hs
    exact (not_lt_of_ge (hmax x hequal)) hs
  have hconst (i : I) : relDist (H j0) (B (s i))=k+1 := by
    by_contra hne
    have hlt : relDist (H j0) (B (s i))<k+1 := lt_of_le_of_ne (hb j0 (s i)).2 hne
    have hc' : relCost (B (s i)) (H j0) (1-l)<relCost (B x) (H j0) (1-l) := by
      have hh:=hcost i j0
      have hR : (relDist (H j0) (B (s i)):ℝ)<k+1 := by exact_mod_cast hlt
      rw [hbad' j0,Nat.cast_add,Nat.cast_one] at hh
      linarith
    have hs : ∑ j,q j*relCost (B (s i)) (H j) (1-l)<
        ∑ j,q j*relCost (B x) (H j) (1-l) := by
      apply Finset.sum_lt_sum
      · exact fun j _=>mul_le_mul_of_nonneg_left (hcostle i j) (hq j).le
      · exact ⟨j0,Finset.mem_univ _,mul_lt_mul_of_pos_left hc' (hq j0)⟩
    exact hs.ne (hmass i)
  have hfinite : ∀ P Q : Submodule K V,
      (P=H j0 ∨ P=B x ∨ ∃ i,P=(B∘s) i)→(Q=H j0 ∨ Q=B x ∨ ∃ i,Q=(B∘s) i)→ relFinite P Q := by
    intro P Q hP hQ
    rcases hP with rfl|rfl|⟨i,rfl⟩ <;> rcases hQ with rfl|rfl|⟨j,rfl⟩
    · exact relFinite_of_le le_rfl
    · exact (hc j0 x).1
    · exact (hc j0 (s j)).1
    · exact (hc j0 x).2
    · exact (hf x x).1
    · exact (hf x (s j)).1
    · exact (hc j0 (s i)).2
    · exact (hf (s i) x).1
    · exact (hf (s i) (s j)).1
  have hh:=relative_near_bounds (B∘s) p l 0 (fun i=>(hp i).le) hnp hl le_rfl
    (H j0) (B x) (k+1) k hk hfinite hconst (hbad' j0)
    (fun i j=>hd (s i) (s j)) (fun i=>hd x (s i))
    (fun S h1 h2=>by simpa using hnear j0 S h1 h2)
    (by simpa using hlo) (by simpa using hhi)
  omega

end DotExplore.MultiOrbit

end
