import MahlerCurves.Split

/-! A minimum of squared covolume divided by a power of the comparison
scale. Here and below b denotes the square of the length scale. -/

noncomputable section
namespace MahlerCurves
open Module Submodule
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {K V : Submodule ℤ E} {b : ℝ}

structure Optimal (K : Submodule ℤ E) (b : ℝ) (V : Submodule ℤ E) : Prop where
  sub : V ≤ K
  cost : ∀ T ≤ K, disc V * b ^ rk T ≤ disc T * b ^ rk V

theorem IntPairing.by_rank (h : IntPairing K) (n : ℕ) :
    ∃ L ≤ K, ∀ T ≤ K, rk T = n → disc L ≤ disc T ∧ rk L = n := by
  classical
  by_cases h₀ : ∃ T ≤ K, rk T = n
  · let p := fun z : ℕ => ∃ T ≤ K, rk T = n ∧ disc T = (z : ℝ)
    have he : ∃ z, p z := by
      obtain ⟨T,hT,hr⟩ := h₀
      obtain ⟨z,hz⟩ := (h.down hT).disc_nat
      exact ⟨z,T,hT,hr,hz⟩
    obtain ⟨L,hL,hc,hl⟩ := Nat.find_spec he
    refine ⟨L,hL,?_⟩
    intro T hT hr
    obtain ⟨z,hz⟩ := (h.down hT).disc_nat
    rw [hl,hz]
    exact ⟨Nat.cast_le.mpr (Nat.find_min' he ⟨T,hT,hr,hz⟩),hc⟩
  · exact ⟨⊥,bot_le,fun T hT hr => False.elim (h₀ ⟨T,hT,hr⟩)⟩

theorem IntPairing.optimum (h : IntPairing K) (hb : 0 < b) :
    ∃ V, Optimal K b V := by
  classical
  choose L hL hc using h.by_rank
  let s := Finset.range (finrank ℝ E + 1)
  obtain ⟨n,_,hm⟩ := Finset.exists_min_image s
    (fun i => disc (L i) / b ^ rk (L i)) (by simp [s])
  refine ⟨L n,hL n,?_⟩
  intro T hT
  letI := (h.down hT).discrete
  have ht := hm (rk T) (Finset.mem_range.mpr (Nat.lt_succ_of_le (rank_le T)))
  obtain ⟨hu,hr⟩ := hc (rk T) T hT rfl
  rw [hr] at ht
  exact ((div_le_div_iff₀ (pow_pos hb _) (pow_pos hb _)).mp ht).trans
    (mul_le_mul_of_nonneg_right hu (pow_pos hb _).le)

theorem Optimal.upper (h : Optimal K b V) : disc V ≤ b ^ rk V := by
  have h₀ := h.cost ⊥ bot_le
  simpa only [disc_bot,rk,finrank_bot,pow_zero,mul_one,one_mul] using h₀

/-- Every independent family in the projected lattice has large
Gram determinant. No saturation convention is needed. -/
theorem Optimal.residual {ι : Type*} [Fintype ι] (h : Optimal K b V)
    (hi : IntPairing K) (hb : 0 < b) (w : ι → E) (hw : ∀ i, w i ∈ K)
    (hl : LinearIndependent ℝ (out V ∘ w)) :
    b ^ Fintype.card ι ≤ sqVol (out V ∘ w) := by
  letI := (hi.down h.sub).discrete
  let c := Module.finBasis ℤ V
  let v := Sum.elim (rows c) w
  let L := span ℤ (Set.range v)
  have hL : L ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact h.sub (rows_mem c i)
    | inr i => exact hw i
  letI := (hi.down hL).discrete
  have hv : sqVol v = disc V * sqVol (out V ∘ w) := extend_disc c w
  have hx : 0 < sqVol v := hv.symm ▸ mul_pos (disc_pos V) (sqVol_pos hl)
  obtain ⟨hd,hr⟩ := disc_frame (L := L) v rfl (independent_of_sqVol hx)
  have hm := h.cost L hL
  rw [hr,Fintype.card_sum,Fintype.card_fin,hd,hv,pow_add] at hm
  apply le_of_mul_le_mul_left _ (mul_pos (disc_pos V) (pow_pos hb (rk V)))
  convert hm using 1 <;> ring

end MahlerCurves
