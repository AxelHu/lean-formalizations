module
public import WeightBlocks.Counting

/-!
# An explicit block-length theorem on the original finite alphabet
All information in this statement uses natural logarithms.  The law is on
exactly N letters, even though q*N candidates are used in its construction.
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Real Finset

variable {I F : Type*} [Fintype I] [Nonempty I] [Fintype F]
variable {p : F → ℝ} {V : I → Set (F → ℝ)} {q N : ℕ} {τ c : ℝ}

theorem entropy_threshold (hN : 0 < N)
    (hc : 0 ≤ c) (ht : 0 < τ)
    (hf : (c + 3*τ)*N + Fintype.card I ≤ (N:ℝ)+1)
    (hq : (144:ℝ) ≤ q*τ^3)
    (d : ∀ j, Family p (V j))
    (hlarge : ∀ j, ∀ b ∈ convexHull ℝ (V j), (∀ z, 0 < b z) →
      2 + log q ≤ τ * (-scoreLog p b)) :
    ∃ h : I → ℝ, (∀ j, Optimum p (V j) (h j)) ∧
      ∃ μ : (Fin N → F) → ℝ, Law μ ∧
        ∀ j, ∀ v : Fin N → F → ℝ, (∀ i, v i ∈ V j) →
          ∑ z, μ z * ∏ i, v i (z i) ≤ exp (-(c*N*h j)) := by
  choose a h g P ho hv using fun j => (d j).prices
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hj : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α:=I))
  have hq' : 0 < q := by
    by_contra! hz
    rw [show q = 0 by omega, Nat.cast_zero,zero_mul] at hq
    norm_num at hq
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq'
  have hq₀ : (0:ℝ) < q := by linarith
  have hb : c+2*τ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [hf,hj,mul_pos ht hn]
  have hi : (Fintype.card I:ℝ) ≤ N := by
    have hj' : (Fintype.card I:ℝ) < (N:ℝ)+1 := by
      linarith only [hf, mul_pos (show 0 < c+3*τ by linarith) hn]
    exact_mod_cast (Nat.le_of_lt_succ (show Fintype.card I < N+1 by exact_mod_cast hj'))
  let α := (c+2*τ)/q
  have hα : 0 ≤ α := div_nonneg (by linarith) hq₀.le
  have hα' : α ≤ 1 := (div_le_iff₀ hq₀).mpr (by linarith)
  have h₁ : 72*α/τ^2 ≤ τ/2 := by
    unfold α
    field_simp
    linarith only [hq,hb]
  have hres : (Fintype.card I:ℝ) * (72*α/τ^2) ≤ τ*N/2 := by
    have hh := mul_le_mul hi h₁ (by positivity) hn.le
    linarith only [hh]
  have hcost : ((q*N:ℕ):ℝ)*α + τ*N + (Fintype.card I:ℝ) ≤ N+1 := by
    have he : ((q*N:ℕ):ℝ)*α = N*(c+2*τ) := by
      rw [Nat.cast_mul]
      unfold α
      field_simp
    rw [he]
    linarith only [hf]
  obtain ⟨μ,hμ,hbox⟩ := compressed_frostman P ht (mul_pos ht hn) hα hα' hres hcost
  refine ⟨h,ho,μ,hμ,fun j v hw => ?_⟩
  have he : 2 + log q ≤ τ*h j := by
    obtain ⟨b,hb',hb'',he⟩ := (ho j).attained
    rw [← he]
    exact hlarge j b hb' hb''
  exact (hbox j v (fun i => hv j _ (hw i))).trans
    (pay_choices hN hq' hb ht.le (le_trans zero_le_one (P j).h_high) he)

end
end WeightBlocks.Pool
