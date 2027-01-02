module
public import TriplePrice.CompatibleCharges
public import TriplePrice.BinaryRow

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K : Type*} [Field K] {w : Profile.Value K} {c : ℝ} {z : K} {r : ℕ}

/-- The two tests of (29). The charge is that of the opposite short bit. -/
def readBit (w : Profile.Value K) (u : ℝ) (hu : 0 ≤ u) : Level (Bool → K) where
  ok f t := (scalarLevel w).ok (f false) t ∧ (scalarLevel w).ok (f true-f false) (t+u)
  zero t := by simp only [Pi.zero_apply,sub_self]; exact ⟨(scalarLevel w).zero _,(scalarLevel w).zero _⟩
  one := by simp only [Pi.one_apply,sub_self];exact ⟨(scalarLevel w).one,(scalarLevel w).zero _⟩
  mono hf h := ⟨(scalarLevel w).mono hf.1 h, (scalarLevel w).mono hf.2 (by linarith)⟩
  sub {f g t} hf hg := by
    refine ⟨(scalarLevel w).sub hf.1 hg.1,?_⟩
    simp only [Pi.sub_apply,sub_sub_sub_comm (f true) (g true) (f false) (g false)]
    exact (scalarLevel w).sub hf.2 hg.2
  mul {f g t t'} hf hg := by
    let L := scalarLevel w
    have ht : L.ok (g true) t' := by
      simpa only [sub_add_cancel] using L.add (L.mono hg.2 (show t' ≤ t'+u by linarith)) hg.1
    refine ⟨L.mul hf.1 hg.1,?_⟩
    simp only [Pi.mul_apply]
    rw [show f true*g true - f false*g false =
      (f true-f false)*g true + f false*(g true-g false) by ring]
    exact L.add (L.times hf.2 ht (by linarith)) (L.times hf.1 hg.2 (by linarith))

theorem read_constants (w : Profile.Value K) {u : ℝ} (hu : 0 ≤ u) :
    Respects w (readBit w u hu) (coefficients Bool K) := by
  intro a t ha
  refine ⟨ha,?_⟩
  change (scalarLevel w).ok (a-a) (t+u)
  rw [sub_self]
  exact (scalarLevel w).zero _

def signBit (r : ℕ) (z : K) (x : Bool) : K := if x then phase 2 r z else 1

theorem sign_square (hz : IsPrimitiveRoot z (2^(r+2))) : signBit r z ^ 2 = 1 := by
  funext i
  cases i
  · simp [signBit]
  simpa only [Pi.pow_apply,Pi.one_apply,signBit,ite_true] using
    (primitive_phase Nat.prime_two hz).pow_eq_one

theorem sign_charge [CharZero K] (hw : w.v 2 = 1) (hz : IsPrimitiveRoot z (2^(r+2)))
    (hc : 0 ≤ 1-c) : (readBit w (1-c) hc).ok (signBit r z-1) c := by
  have he := (phase_value (w := w) Nat.prime_two (by simpa using hw) hz).2
  rw [binary_levels.1] at he
  constructor
  · simpa only [Pi.sub_apply,Pi.one_apply,signBit,Bool.false_eq_true,ite_false,sub_self]
      using (scalarLevel w).zero c
  simp only [Pi.sub_apply,Pi.one_apply,signBit,Bool.false_eq_true,ite_false,ite_true,sub_self,sub_zero]
  intro _
  linarith

end TriplePrice.Charged.Roots
