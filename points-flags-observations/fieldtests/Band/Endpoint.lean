import Band.Quotients
import Band.EndWord

/-! # Combining the scales and the two frequency estimates -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Band
open Paired Pullback Alignment Tempo
open scoped ComplexConjugate
universe u

section Savings

variable {P δ b b₁ b₂ β M S C t : ℝ} {i : ℕ}

lemma phase_price (hP : 1 ≤ P) (hδ : 0 < δ) (ht : |t| ≤ P^i) :
    2 * |t| * (2*(δ/(2*P))^i/δ^i) ≤ 4 * (1/2:ℝ)^i := by
  have hp := zero_lt_one.trans_le hP
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht two_pos.le)
    (by positivity : 0 ≤ 2*(δ/(2*P))^i/δ^i)).trans_eq
  rw [div_pow,mul_pow,div_pow]
  field_simp
  ring

lemma common_rate (hb : 0 < b) (hb' : b < 1) (h₁ : 0 < b₁) (h₁' : b₁ < 1)
    (h₂ : 0 < b₂) (h₂' : b₂ < 1) (hβ : 0 < β)
    (hδ : 0 < δ) (hδ' : δ < 1) (hc : 0 < C) (hm : 0 < M) (hs : 0 < S)
    (hp : 1 ≤ P) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ᶠ i : ℕ in atTop, ∀ t : ℝ, |t| ≤ P^i →
      b^i+(C*(δ^i)^β+M*b₁^i) +
        2*(2*|t| * (2*(δ/(2*P))^i/δ^i)+2*(M*b₁^i+M*b₁^i+S*b₂^i)) ≤ (d^i)^2 := by
  let a := max (max b (δ^β)) (max b₁ (max b₂ (1/2:ℝ)))
  have h₀ : b ≤ a := (le_max_left ..).trans (le_max_left ..)
  have hd : δ^β ≤ a := (le_max_right ..).trans (le_max_left ..)
  have hu : b₁ ≤ a := (le_max_left ..).trans (le_max_right ..)
  have hv : b₂ ≤ a := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hw : (1/2:ℝ) ≤ a := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have ha := hb.trans_le h₀
  have ha' : a < 1 := max_lt
    (max_lt hb' (Real.rpow_lt_one hδ.le hδ' hβ))
    (max_lt h₁' (max_lt h₂' (by norm_num)))
  obtain ⟨v,av,vl⟩ := exists_between ha'
  have vp := ha.trans av
  have hv' := Real.sq_sqrt vp.le
  refine ⟨Real.sqrt v, Real.sqrt_pos.mpr vp, by nlinarith, ?_⟩
  filter_upwards [absorb ha av (9+C+9*M+4*S)] with i hi
  intro t ht
  rw [pow_right_comm _ i 2,hv',← Real.rpow_pow_comm hδ.le]
  have hA := pow_le_pow_left₀ hb.le h₀ i
  have hB := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_pos_of_pos hδ β).le hd i) hc.le
  have hC := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le hu i) hm.le
  have hD := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.le hv i) hs.le
  have hE := (phase_price hp hδ ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hw i) (by norm_num))
  linarith only [hi,hA,hB,hC,hD,hE]

end Savings

section Conclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k j i : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] {T : Endo E} {J C β u h η : ℝ}
    {ν : Measure E} [IsProbabilityMeasure ν]
variable [Nontrivial E] {F P H d a' b M : ℝ} {L A l : ℕ} {e v : E} {δ R U : ℝ}

theorem to_input (hm : Coeff m s) (hs : 0 < s) (hv : Rates m α r D)
    (hc : Control m) (hd : 1 < Module.finrank ℝ E)
    (hn : ∀ᵐ y ∂ν, ‖y‖ = 1) (hP : 1 ≤ P) (h : Ratios ν F P) :
    Input m ν F P := by
  obtain ⟨e,he⟩ : ∃ e : E, ‖e‖ = 1 := by
    obtain ⟨v,hv⟩ := exists_ne (0:E)
    exact ⟨axis v,axis_unit hv⟩
  obtain ⟨β,C,hβ,hc,hl⟩ := hc.vectors
  obtain ⟨δ,b,hδ,hδ',hb,hb',hu⟩ := h
  have h₁ := zero_lt_one.trans_le hP
  have hl' : 0 < δ/(2*P) := by positivity
  have hh : δ/(2*P) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨A,M,b₁,ha⟩ := hv.estimates hl hβ hc hδ hδ'
  obtain ⟨B,S,b₂,hb₂⟩ := hv.estimates hl hβ hc hl' hh
  obtain ⟨d,hd₀,hd₁,h₀⟩ := common_rate hb hb' ha.rate ha.decay hb₂.rate hb₂.decay
    hβ hδ hδ' hc ha.pos hb₂.pos hP
  intro L
  let k := max L (max A B)
  have hA : A ≤ k := (le_max_left ..).trans (le_max_right ..)
  have hB : B ≤ k := (le_max_right ..).trans (le_max_right ..)
  refine ⟨k,d,le_max_left ..,hd₀,hd₁,?_⟩
  filter_upwards [hu,h₀] with i hratio htotal
  intro t ht ht'
  have hv' : Strip (word m (k*i)) e (δ^i) (M*b₁^i) :=
    fun x hx ↦ ha.avoid _ _ (Nat.mul_le_mul_right i hA) e x he hx
  have hw : Synced (word m (k*i)) (2*(δ/(2*P))^i) (S*b₂^i) :=
    hb₂.couple _ _ (Nat.mul_le_mul_right i hB)
  exact (from_rows (word_coeff hm hs _).mB hl hd he hv' hw
    (pow_pos hδ i) (by positivity) hn (pow_pos hb i).le (hratio t ht ht')).trans (htotal t ht')

theorem whole_band (hm : Coeff m s) (hs : 0 < s) (hv : Rates m α r D)
    (hc : Control m) (hd : 1 < Module.finrank ℝ E) (hν : Invariant m ν)
    (hP : 1 ≤ P) (h : Ratios ν F P) : Ends m F P :=
  ends hm hs hv hc hν hP (to_input hm hs hv hc hd hν.unit hP h)

end Conclusion

end Band
end
