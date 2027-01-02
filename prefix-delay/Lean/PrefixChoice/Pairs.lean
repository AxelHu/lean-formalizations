module
public import PrefixChoice.Remove

/-!
# Detecting a forced earlier label in a retained pair

A product column has zero two-by-two minors. Both fitted coefficients
are units in the residue field. An incompatible earlier label would
then create a forbidden unit coefficient at a crossed pair.
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset
open scoped Classical

variable {X Y B C U V : Type*} {n p : ℕ}

def legalPair (g : Y → Fin n → Bool → B × C) (j : Fin n) (b : Bool) (a : B × C) :=
  ∃ i, g i j b = a

def rectangle (u : B × C → ℤ) : Prop :=
  ∀ a d : B × C, u a * u d = u (a.1,d.2) * u (d.1,a.2)

theorem tensor_pair (u : B → ℤ) (w : C → ℤ) :
    rectangle (fun a => u a.1 * w a.2) := by
  intro _ _
  ring

structure Clock (source : ℕ → X → U) (target : ℕ → Y → V)
    (w : X → Fin n → Bool → B × C → ℤ) (g : Y → Fin n → Bool → B × C) : Prop where
  pure : ∀ x j b, rectangle (w x j b)
  legal : ∀ y z j b, (g y j b).2 = (g z j b).2 → (g y j b).1 = (g z j b).1
  past : ∀ i y z j b, i ≤ 4*j.val+1 →
    (g y j b).1 = (g z j b).1 → target i y = target i z
  shared : ∀ i x z j b, 4*j.val+4 ≤ i →
    source i x = source i z → w x j b = w z j b
  terminal : ∀ i x z, 4*n+4 ≤ i → source i x = source i z → x = z

variable {source : ℕ → X → U} {target : ℕ → Y → V}
    {w : X → Fin n → Bool → B × C → ℤ} {g : Y → Fin n → Bool → B × C}

theorem Clock.read [Fact p.Prime] (h : Clock source target w g)
    (i k : ℕ) {x x' : X} {y y' : Y} (j : Fin n) (b : Bool)
    (hi : i ≤ 4*j.val+1) (hk : 4*j.val+4 ≤ k)
    (he : source k x = source k x')
    (hg : ¬ spoiled p (legalPair g j) (w x j))
    (hn : ¬ (p : ℤ) ∣ w x j b (g y j b))
    (hn' : ¬ (p : ℤ) ∣ w x' j b (g y' j b)) :
    target i y = target i y' := by
  have hs := h.shared k x x' j b hk he
  rw [← hs] at hn'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn hn'
  have hc := congrArg (fun r : ℤ => (r : ZMod p))
    (h.pure x j b (g y j b) (g y' j b))
  simp only [Int.cast_mul] at hc
  have hd := mul_ne_zero hn hn'
  rw [hc] at hd
  have hl : legalPair g j b ((g y j b).1,(g y' j b).2) := by
    by_contra hz
    exact hg ⟨b,_,hz,left_ne_zero_of_mul hd⟩
  obtain ⟨z,hz⟩ := hl
  refine h.past i y y' j b hi ?_
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  exact h₁.symm.trans (h.legal z y' j b h₂)

end PrefixChoice.Delay
