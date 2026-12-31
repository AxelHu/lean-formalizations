module
public import CommutingLifts.LieVerticesCountingTransitive

/-!
# Joint transporter counts for two consecutive ranks
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin

variable {n p b : ℕ} {E D V W U : Subgroup (Sn n)}

def pair (E D V U : Subgroup (Sn n)) :=
  (transporter D U).filter (fun g => move g E = V)

@[simp] theorem mem_pair {g : Sn n} :
    g ∈ pair E D V U ↔ move g D = U ∧ move g E = V := by
  rw [pair,mem_filter,mem_transporter]

theorem pair_swap {a : Sn n} (hu : move a U = U) (hv : move a V = W) :
    (pair E D V U).card = (pair E D W U).card := by
  refine card_nbij' (a * ·) (a⁻¹ * ·) ?_ ?_ (fun g _ => inv_mul_cancel_left a g)
    (fun g _ => mul_inv_cancel_left a g)
  · intro g hg
    obtain ⟨hd,he⟩ := mem_pair.mp hg
    apply mem_pair.mpr
    rw [move_mul,move_mul,hd,he]
    exact ⟨hu,hv⟩
  · intro g hg
    obtain ⟨hd,he⟩ := mem_pair.mp hg
    apply mem_pair.mpr
    rw [move_mul,move_mul,hd,he]
    exact ⟨by rw [← hu,← move_mul,inv_mul_cancel,move_one,hu],
      by rw [← hv,← move_mul,inv_mul_cancel,move_one]⟩

variable [hp : Fact p.Prime]

theorem pair_split (hU : Supported U (Letter n) p) (he : E ≤ D)
    (hE : height p E = b) (hU' : height p U = b+1)
    (hv : V ≤ U) (hV : height p V = b) :
    (transporter D U).card =
      (hyperplanes p (Letter n) ⊥ U).card * (pair E D V U).card := by
  have hm : Set.MapsTo (fun g => move g E) ↑(transporter D U)
      ↑(hyperplanes p (Letter n) ⊥ U) := by
    intro g hg
    have hq : move g E ≤ U := ((move_le g).mpr he).trans_eq (mem_transporter.mp hg)
    exact (mem_hyperplane hU).mpr ((height_step hU hq).mpr
      (by rw [(move_conjugate g E).level,hE,hU']))
  have hs (W : Subgroup (Sn n)) (hw : W ∈ hyperplanes p (Letter n) ⊥ U) :
      ((transporter D U).filter (fun g => move g E = W)).card = (pair E D V U).card := by
    have hwu := (mem_hyperplane hU).mp hw
    have hx := (height_step hU hwu.1).mp hwu
    obtain ⟨a,ha,ha'⟩ := normalizer_transitive hU hwu.1 hv (by omega)
    exact pair_swap ha ha'
  rw [card_eq_sum_card_fiberwise hm,sum_congr rfl hs,sum_const,smul_eq_mul]

/-- A specified consecutive pair carries exactly the mass subtracted in one step. -/
theorem pair_mass (hn : 1 ≤ n) (hD : Supported D (Letter n) p) (he : E ≤ D)
    (hE : height p E = b) (hd : height p D = b + 1)
    (hU : Supported U (Letter n) p) (hu : height p U = b+1)
    (hv : V ≤ U) (hV : height p V = b) :
    (pair E D V U).card = n * (size p b * ((p-1) * localSize p n (b+1))) := by
  have hc := hyperplane_count hU (bot_le : (⊥ : Subgroup (Sn n)) ≤ U)
  rw [height_bot,hu,Nat.sub_zero] at hc
  have h := pair_split hU he hE hu hv hV
  rw [transporter_mass hn hD hU hd hu, size_succ, ← hc] at h
  have hpos : 0 < (hyperplanes p (Letter n) ⊥ U).card := by
    have : 0 < p^(b+1)-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt (by omega))
    rw [← hc] at this
    exact Nat.pos_of_mul_pos_right this
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [← h]
  ac_rfl

end
end CommutingLifts.LieVertices.Counting
