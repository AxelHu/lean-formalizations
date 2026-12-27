module
public import FractionalOrbit.PackingInfinite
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
theorem invariant_obstacle_threshold (T : I → V →ₗ[K] V)
    (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) [FiniteDimensional K W] (r t n : ℕ)
    (hr : 0 < r) (ht : 0 < t) (htr : t ≤ r) (hrW : finrank K W = r)
    (hn : 0 < n) (hrD : r ≤ n+1)
    (hthreshold : (r : ℚ) * (((r : ℚ)-1)/(t : ℚ)+1/(r : ℚ)) < ((n+1 : ℕ) : ℚ))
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
  let c : ℚ := ((r : ℚ) - 1)/(t : ℚ) + 1/(r : ℚ)
  let d : ℚ := ((n+1 : ℕ) : ℚ)
  have hrp : 0 < (r : ℚ) := by exact_mod_cast hr
  have htp : 0 < (t : ℚ) := by exact_mod_cast ht
  have hdp : 0 < d := by dsimp [d]; positivity
  have h1r : (1 : ℚ) ≤ r := by exact_mod_cast hr
  have hcp : 0 < c := add_pos_of_nonneg_of_pos
    (div_nonneg (sub_nonneg.mpr h1r) htp.le) (by positivity)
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
  have hfrac := fractional_intersecting_infinite U r t ht htr hUi hUij x hx hpack
  have hxsum : ∑ i : S, x i = 1/ρ := by
    change (∑ i : S, coinWeight cs.length i.val / ρ) = _
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => coinWeight cs.length i / ρ),
      ← Finset.sum_div, coinWeight_norm]
  rw [hxsum] at hfrac
  exact (not_le_of_gt hmass) hfrac

/-- Exact improved r²−r+1 dimension bound for pairwise intersecting orbits. -/
theorem invariant_obstacle_intersecting (T : I → V →ₗ[K] V)
    (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) [FiniteDimensional K W] (r : ℕ)
    (hr : 0 < r) (hrW : finrank K W = r)
    (hinter : ∀ a b : List I,
      W.map (word T a) ⊓ W.map (word T b) ≠ (⊥ : Submodule K V)) :
    ∃ H : Submodule K V, FiniteDimensional K H ∧ finrank K H ≤ r*(r-1)+1 ∧
      (∀ i, H.map (T i) ≤ H) ∧ W ⊓ H ≠ ⊥ := by
  have hn : 0 < r*(r-1)+1 := Nat.zero_lt_succ _
  have hD : r ≤ r*(r-1)+1+1 := by
    have hh : r-1 ≤ r*(r-1) := by
      simpa using Nat.mul_le_mul_right (r-1) (show 1 ≤ r by omega)
    omega
  have hthreshold : (r : ℚ)*(((r : ℚ)-1)/(1 : ℕ)+1/(r : ℚ)) <
      ((r*(r-1)+1+1 : ℕ) : ℚ) := by
    have hne : (r : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
    rw [mul_add, mul_one_div_cancel hne]
    norm_num
  have htint (a b : List I) :
      1 ≤ finrank K (W.map (word T a) ⊓ W.map (word T b) : Submodule K V) := by
    by_contra! h
    exact hinter a b ((Submodule.finrank_eq_zero).1 (by omega))
  obtain ⟨H, hfin, hdim, hInv, hnz⟩ :=
    invariant_obstacle_threshold T inj W r 1 (r*(r-1)+1) hr (by decide)
      (by omega) hrW hn hD hthreshold htint
  exact ⟨H,hfin,by omega,hInv,hnz⟩

/-- General t-intersection improvement: floor(r(r−1)/t)+1. -/
theorem invariant_obstacle_t_intersecting (T : I → V →ₗ[K] V)
    (inj : ∀ i, Function.Injective (T i))
    (W : Submodule K V) [FiniteDimensional K W] (r t : ℕ)
    (hr : 0 < r) (ht : 0 < t) (htr : t ≤ r) (hrW : finrank K W = r)
    (hinter : ∀ a b : List I,
      t ≤ finrank K (W.map (word T a) ⊓ W.map (word T b) : Submodule K V)) :
    ∃ H : Submodule K V, FiniteDimensional K H ∧ finrank K H ≤ r*(r-1)/t+1 ∧
      (∀ i, H.map (T i) ≤ H) ∧ W ⊓ H ≠ ⊥ := by
  let q := r*(r-1)/t
  have hq : r-1 ≤ q := by
    apply (Nat.le_div_iff_mul_le ht).2
    calc
      (r-1)*t ≤ (r-1)*r := Nat.mul_le_mul_left _ htr
      _ = r*(r-1) := by rw [Nat.mul_comm]
  have hD : r ≤ q+1+1 := by omega
  have hq' : r*(r-1) < (q+1)*t :=
    (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_self q)
  have hqRat : (r : ℚ)*((r : ℚ)-1) < ((q : ℚ)+1)*(t : ℚ) := by
    have hh : ((r*(r-1) : ℕ) : ℚ) < (((q+1)*t : ℕ) : ℚ) := by exact_mod_cast hq'
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at hh
    exact hh
  have htp : 0 < (t : ℚ) := by exact_mod_cast ht
  have hne : (r : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have hthreshold : (r : ℚ)*(((r : ℚ)-1)/(t : ℚ)+1/(r : ℚ)) <
      ((q+1+1 : ℕ) : ℚ) := by
    rw [mul_add, ← mul_div_assoc, mul_one_div_cancel hne]
    have hh := (div_lt_iff₀ htp).2 hqRat
    push_cast
    linarith
  obtain ⟨H,hfin,hdim,hInv,hnz⟩ :=
    invariant_obstacle_threshold T inj W r t (q+1) hr ht htr hrW
      (Nat.zero_lt_succ _) hD hthreshold hinter
  exact ⟨H,hfin,by omega,hInv,hnz⟩

end DotExplore.Packing

end
