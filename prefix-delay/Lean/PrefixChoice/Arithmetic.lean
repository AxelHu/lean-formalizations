module
public import PrefixChoice.Window

/-!
# Integral multiples force actual assignments at bounded lookahead

The hypotheses give a single integer entry table on all observations,
a factorization of the leaf error, and the elementary prefix laws.
No field of characteristic zero is used in the extraction.
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset
open scoped Classical

variable {X Y R B C U V : Type*} [Fintype X] [Fintype Y] [Fintype R]
  [Fintype B] [Fintype C] [DecidableEq Y]
  {n : ℕ} {source : ℕ → X → U} {target : ℕ → Y → V}
  {w : X → Fin n → Bool → B × C → ℤ} {g : Y → Fin n → Bool → B × C}

def Reads (source : ℕ → X → U) (target : ℕ → Y → V) (d : ℕ)
    (u : Finset Y) (f : ↥u ↪ X) : Prop :=
  ∀ i (y z : ↥u), source (i+d) (f y) = source (i+d) (f z) →
    target i y.val = target i z.val

theorem prime_delay {p v : ℕ} [Fact p.Prime] {c : ℤ} (hc : (c : ZMod p) ≠ 0)
    (clock : Clock source target w g)
    (Crt : Certificate ((p : ℤ)^v * c) R w g)
    (m : ℕ) {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ u : Finset Y, ∃ f : ↥u ↪ X, Reads source target (lag m v) u f ∧
    ((Fintype.card Y - Fintype.card R - u.card : ℕ) : ℚ) * t^v ≤
      (Fintype.card X : ℚ) * rate p t ^ m := by
  obtain ⟨s,hs⟩ := choose_common (p := p) m v ht hu (legalPair g) w
  have hl : ∀ i j b, legalPair g j b (g i j b) := fun i _ _ => ⟨i,rfl⟩
  obtain ⟨f,hf⟩ := Crt.match_all hl hc s
  obtain ⟨u,a,hcard,ha⟩ := remove_columns f (excluded m v (legalPair g) w s)
  refine ⟨u,a,clock.trace u a s ?_ ?_,?_⟩
  · intro i
    by_contra! hi
    exact (ha i).2 (mem_filter.mpr ⟨mem_univ _,hi,(hf _ _ (ha i).1).2⟩)
  · exact fun i => (hf _ _ (ha i).1).1
  · have hn : Fintype.card Y - Fintype.card R - u.card ≤
        (excluded m v (legalPair g) w s).card := by omega
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (pow_nonneg ht v)).trans hs

theorem unit_delay (clock : Clock source target w g)
    (Crt : Certificate 1 R w g) (m : ℕ) :
    ∃ u : Finset Y, ∃ f : ↥u ↪ X, Reads source target (4*m+2) u f ∧
    ((Fintype.card Y - Fintype.card R - u.card : ℕ) : ℚ) ≤
      (Fintype.card X : ℚ) * (3/4 : ℚ)^m := by
  have hc : ((1 : ℤ) : ZMod 2) ≠ 0 := by simp
  have hc' : Certificate ((2 : ℕ)^(0 : ℕ) * (1 : ℤ)) R w g := by simpa using Crt
  have hr : rate 2 0 = (3/4 : ℚ) := by norm_num [rate]
  simpa only [lag,mul_zero,add_zero,pow_zero,mul_one,hr] using
    prime_delay (v := 0) hc clock hc' m (t := 0) le_rfl zero_le_one

end PrefixChoice.Delay
