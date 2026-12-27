module
public import FractionalOrbit.DesignGapInfinite
public import AdaptiveWords.Reader

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing
open AdaptiveWords

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Starting with actual injective generators and a t-intersecting orbit, a
dimension threshold strictly above r*((r−1)/t+1/r) forces an invariant obstacle.
This uses actual coin distributions, not an assumed packing. -/
theorem invariant_obstacle_no_design (T : I → V →ₗ[K] V)
    (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) [FiniteDimensional K W] (r t n : ℕ)
    (hr : 0 < r) (ht : 0 < t) (htr : t < r) (hrW : finrank K W = r)
    (hn : 0 < n) (hrD : r ≤ n+1)
    (hvα : ((n+1:ℕ):ℚ) = (r:ℚ)*(((r:ℚ)-1)/(t:ℚ)+1/(r:ℚ)))
    (hno : ¬ HasIncidenceDesign r t)
    (hinter : ∀ a b : List I,
      t ≤ finrank K (W.map (word T a) ⊓ W.map (word T b) : Submodule K V)) :
    ∃ H : Submodule K V, FiniteDimensional K H ∧ finrank K H < n+1 ∧
      (∀ i, H.map (T i) ≤ H) ∧ W ⊓ H ≠ ⊥ := by
  classical
  by_contra! hnone
  have hobs : ∀ A : Submodule K V, FiniteDimensional K A → finrank K A < n+1 →
      (∀ i, A.map (T i) ≤ A) → W ⊓ A = ⊥ := by
    intro A hA hdim hAi
    exact hnone A hA hdim hAi
  let c : ℚ := (r:ℚ)*(n:ℚ)/((t:ℚ)*(n:ℚ)+((r:ℚ)-t))
  let d : ℚ := ((n+1 : ℕ) : ℚ)
  have hrp : 0 < (r : ℚ) := by exact_mod_cast hr
  have htp : 0 < (t : ℚ) := by exact_mod_cast ht
  have hdp : 0 < d := by dsimp [d]; positivity
  have hnQ : 0 < (n:ℚ) := by exact_mod_cast hn
  have hrt : 0 < (r:ℚ)-(t:ℚ) := sub_pos.mpr (by exact_mod_cast htr)
  have hcden : 0<(t:ℚ)*(n:ℚ)+((r:ℚ)-t) := add_pos (mul_pos htp hnQ) hrt
  have hcp : 0 < c := by unfold c; exact div_pos (mul_pos hrp hnQ) hcden
  have hthreshold : (r:ℚ)*c < d := by
    unfold c
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hcden).2
    have hh : d*(t:ℚ)+((r:ℚ)-t) = (r:ℚ)*r := by
      unfold d
      rw [hvα]
      field_simp
      ring
    rw [← mul_assoc,← hh]
    have hd1 : d=(n:ℚ)+1 := by simp [d]
    rw [hd1]
    nlinarith only [hrt]
  let a : ℚ := (r : ℚ)/d
  have hap : 0 < a := div_pos hrp hdp
  have halt : a < 1/c := (div_lt_div_iff₀ hdp hcp).2 (by simpa [c,d] using hthreshold)
  let ε := (1/c-a)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let ρ := a + ε
  have hρ : 0 < ρ := add_pos hap hε
  have hρlt : ρ < 1/c := by dsimp [ρ,ε]; linarith
  have hmass : c < 1/ρ := by
    apply (lt_div_iff₀ hρ).2
    have hh := (lt_div_iff₀ hcp).1 hρlt
    linarith
  obtain ⟨cs, hcs⟩ := uniform_epsilon T inj W n hn (by rw [hrW]; exact hrD) hobs ε hε
  let S := coinSet cs.length
  let U : S → Submodule K V := fun i => W.map (word T (selected cs i.val))
  let p : S → ℚ := fun i => coinWeight cs.length i.val
  let x : S → ℚ := fun i => p i / ρ
  let : ∀ i : S, FiniteDimensional K (U i) := fun i => inferInstance
  have hUi (i : S) : finrank K (U i) = r := by
    change finrank K (W.map (word T (selected cs i.val))) = r
    rw [← (Submodule.equivMapOfInjective _ (word_injective T inj _) W).finrank_eq, hrW]
  have hUij (i j : S) : t ≤ finrank K (U i ⊓ U j : Submodule K V) :=
    hinter (selected cs i.val) (selected cs j.val)
  have hx (i : S) : 0 ≤ x i :=
    div_nonneg (coinWeight_nonneg cs.length i.val i.property) hρ.le
  have hrow (A : Submodule K V) : rowValue x (profile U A) =
      mean S (coinWeight cs.length) T W (selected cs) A / ρ := by
    unfold rowValue mean
    simp only [x,p,U,profile]
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl)
      (fun i => (coinWeight cs.length i / ρ) * (finrank K (W.map (word T (selected cs i)) ⊓ A : Submodule K V) : ℚ))]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold score
    ring
  have hpack (A : Submodule K V) (hA : FiniteDimensional K A) :
      rowValue x (profile U A) ≤ (finrank K A : ℚ) := by
    by_cases hzero : finrank K A = 0
    · have heq := (Submodule.finrank_eq_zero).1 hzero
      subst A
      simp [rowValue, profile_bot]
    rw [hrow]
    apply (div_le_iff₀ hρ).2
    have hm := hcs A hA
    rw [hrW] at hm
    have hat : (1 : ℚ) ≤ finrank K A := by exact_mod_cast Nat.pos_of_ne_zero hzero
    calc
      mean S (coinWeight cs.length) T W (selected cs) A ≤
          line r n (finrank K A) + ε := hm
      _ = a * (finrank K A : ℚ) + ε := by
        unfold line a d
        push_cast
        ring
      _ ≤ (finrank K A : ℚ) * ρ := by
        dsimp [ρ]
        nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hat)]
  have hfrac := fractional_no_design_infinite U r t (n+1) ht htr (by omega) hvα hno hUi hUij x hx hpack
  simp only [Nat.add_sub_cancel] at hfrac
  change ∑ i : S,x i ≤ c at hfrac
  have hxsum : ∑ i : S, x i = 1/ρ := by
    change (∑ i : S, coinWeight cs.length i.val / ρ) = _
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => coinWeight cs.length i / ρ),
      ← Finset.sum_div, coinWeight_norm]
  rw [hxsum] at hfrac
  exact (not_le_of_gt hmass) hfrac


end DotExplore.Packing

end
