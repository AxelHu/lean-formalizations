module
public import PrefixChoice.JointSupport
public import Mathlib.Algebra.Field.ZMod

/-!
# The scalar tests of a simultaneous integer decoder
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset Matrix Module
open scoped Classical

abbrev BitField := ZMod 2

variable {R S : Type} [Fintype R] [Fintype S]

def Decode (u v : R → S → ℤ) (a : R → ℤ) (d : ℤ) : Prop :=
  ∀ i j, ∑ r, a r * u r i * v r j = if i = j then d else 0

def reduce (v : R → S → ℤ) (A : Finset R) (r : ↥A) (i : S) : BitField := v r i

def liftBits (z : S → BitField) (i : S) : ℤ := (z i).val

theorem parity_zero (x : ℤ) : (x : BitField) = 0 ↔ 2 ∣ x := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd x 2

theorem dot_lift (w : S → ℤ) (z : S → BitField) :
    ((w ⬝ᵥ liftBits z : ℤ) : BitField) = (fun i => (w i : BitField)) ⬝ᵥ z := by
  simp [dotProduct,liftBits]

variable {u v : R → S → ℤ} {a : R → ℤ} {d : ℤ}

omit [Fintype S] in
theorem Decode.transpose (h : Decode u v a d) : Decode v u a d := by
  intro i j
  simpa [eq_comm,mul_right_comm] using h j i

theorem Decode.act (h : Decode u v a d) (z : S → ℤ) (i : S) :
    ∑ r, a r * (v r ⬝ᵥ z) * u r i = d * z i := by
  calc
    _ = ∑ r, ∑ j, a r * u r i * v r j * z j := by
      apply sum_congr rfl
      intro r _
      simp only [dotProduct,mul_sum,sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul,h i]
      simp

theorem Decode.relation (h : Decode u v a d) (hd : 2 ∣ d)
    (A : Finset R) (hA : ∀ r ∉ A, 2 ∣ a r) (z : S → BitField) :
    ∑ r : ↥A, ((a r : BitField) * (reduce v A r ⬝ᵥ z)) • reduce u A r = 0 := by
  funext i
  let f := fun r => ((a r * (v r ⬝ᵥ liftBits z) * u r i : ℤ) : BitField)
  have he : (∑ r : ↥A, f r) = 0 := by
    rw [← sum_subtype A (p := fun r => r ∈ A) (fun _ => Iff.rfl) f]
    rw [sum_subset (subset_univ A)]
    · unfold f
      rw [← Int.cast_sum,h.act,Int.cast_mul,(parity_zero _).mpr hd,zero_mul]
    intro r _ hr
    simp [f,(parity_zero _).mpr (hA r hr)]
  simpa [sum_apply,reduce,f,dot_lift] using! he

/-- Each index may use its own test. No genericity over the residue field is needed. -/
theorem support_cost (u v : R → S → ℤ) (A : Finset R)
    (h : ∀ r ∈ A, ∃ a d, Decode u v a d ∧ 2 ∣ d ∧ ¬2 ∣ a r ∧ ∀ s ∉ A, 2 ∣ a s) :
    width (reduce u A) + width (reduce v A) ≤ A.card := by
  rw [← Fintype.card_coe]
  apply joint_support
  intro r
  obtain ⟨a,d,ha,hd,hr,he⟩ := h r r.property
  exact ⟨fun s => (a s : BitField),mt (parity_zero _).mp hr,ha.relation hd A he⟩

end PrefixChoice.Stencil
