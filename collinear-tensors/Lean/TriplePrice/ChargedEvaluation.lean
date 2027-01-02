module
public import TriplePrice.MomentProducts
public import TriplePrice.NewtonEvaluation

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] [CharZero K] {w : Profile.Value K}
    {p r s : ℕ} {z : K} {c : ℝ}

/-- Every low row sees the same capped levels at a cyclic translate of a
residue representative. On the coincident residue we save the full charge. -/
theorem charges_at (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(r+s+1)))
    (hc : 0 ≤ c) (hl : r = 0 ∨ A p / (p:ℝ)^(s+1) ≤ c) (hu : c ≤ A p / (p:ℝ)^s)
    (a : ℕ) :
    let k := a%(p^r)
    let L := levels hp r (nonnegative hp hw hz)
    L.cap ≤ c ∧ (scalarLevel w).ok (z^a-z^k) c ∧
    ∀ i < p^r, (scalarLevel w).ok (z^a-z^i) (L.cost i k) := by
  intro k L
  let H := scalarLevel w
  have hle : r ≤ r+s+1 := by omega
  have ht := nonnegative hp hw hz
  have hcap : L.cap ≤ c := by
    by_cases he : r = 0
    · subst r
      simpa only [L,Layers.cap,Finset.univ_eq_empty,Finset.sum_empty] using hc
    exact (layer_cap hp hw (by omega : 0 < r) hz ht).le.trans (hl.resolve_left he)
  have hk := Nat.mod_lt a (pow_pos hp.pos r)
  have he : H.ok (z^a-z^k) c := by
    have eq : z^a-z^k = z^k*((z^(p^r))^(a/(p^r))-1) := by
      rw [mul_sub,← pow_mul,← pow_add,mul_one,show k+p^r*(a/p^r)=a from Nat.mod_add_div ..]
    rw [eq]
    have h₁ : H.ok z 0 := fun _ => (unit w (pow_pos hp.pos _) hz).ge
    have h₂ : H.ok (z^(p^r)-1) c := fun _ => hu.trans_eq (depth hp hw hz).2.symm
    exact H.times (H.power_zero h₁ k) (H.near_pow hc h₂ _) (by simp)
  refine ⟨hcap,he,?_⟩
  intro i hi
  rw [← sub_add_sub_cancel (z^a) (z^k) (z^i)]
  exact H.add (H.mono he ((L.top i k).trans hcap)) (bound hp hw hz hle ht hk hi)

theorem saved {J : Type*} [Fintype J] (L : Layers J) {g k : ℕ} (hk : k < g)
    (hg : ∀ i, L.n i ∣ g) (c : ℝ) :
    L.total (g-1) + c ≤ ∑ j ∈ range g, (L.cost j k + if j=k then c-L.cap else 0) := by
  have hc : L.cost 0 g = L.cap := by
    apply sum_congr rfl
    intro i _
    rw [Nat.zero_mod,Nat.mod_eq_zero_of_dvd (hg i),ite_eq_left rfl]
  have h₀ := sum_range_succ (fun j => L.cost 0 (j+1)) (g-1)
  rw [show g-1+1=g by omega,floor_sum,floor_sum,hc] at h₀
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hk)]
  linarith [L.lower g k]

end TriplePrice.Charged.Moments
