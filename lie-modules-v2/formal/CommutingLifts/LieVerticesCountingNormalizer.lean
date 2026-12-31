module
public import CommutingLifts.LieVerticesCountingTransport
public import CommutingLifts.LieVerticesCountingActions
public import CommutingLifts.LieVerticesSmallWeylOrder
public import CommutingLifts.LieVerticesSmallElementary

/-!
# Normalizer fibres for free actions on the actual letters
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Actual Dynkin

variable {p n b : ℕ} {E R : Subgroup (Sn n)}

theorem letter_card (n : ℕ) : Nat.card (Letter n) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
  omega

theorem letter_nonempty (hn : 1 ≤ n) : Nonempty (Letter n) :=
  ⟨⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩⟩

theorem symmetric_card (n : ℕ) : Nat.card (Sn n) = n.factorial := by
  rw [Nat.card_perm,letter_card]

def centralOrder (p n b : ℕ) :=
  (p^b)^(n / p^b) * (n / p^b).factorial

variable [hp : Fact p.Prime]

omit hp in
theorem central_factor (hn : 1 ≤ n) (hd : p^b ∣ n) :
    centralOrder p n b = n * orbitFactor p n b := by
  have hd' := Nat.mul_div_cancel' hd
  have hpos : n / p^b ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hd'
    omega
  generalize ht : n / p^b = t at *
  rw [centralOrder, orbitFactor, ite_eq_left hd, ht]
  cases t with
  | zero => contradiction
  | succ t =>
    rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ, ← hd']
    ac_rfl

theorem normalizer_formula (hE : Supported E (Letter n) p) (hb : height p E = b) :
    Nat.card (NormGroup E) = size p b * p^(b.choose 2) * centralOrder p n b := by
  have ho := Small.FreeAction.orbit_product hE
  rw [card_height hE,hb] at ho
  have hd := Nat.div_eq_of_eq_mul_right (pow_pos hp.out.pos _) ho.symm
  rw [Small.FreeAction.normalizer_order hE,aut_count hE hb, card_height hE,hb,
    centralOrder,hd]

theorem order_dvd (hE : Supported E (Letter n) p) (hb : height p E = b) :
    p^b ∣ n := by
  rw [← hb, ← card_height hE]
  exact Small.FreeAction.order_divides hE

theorem normalizer_mass (hn : 1 ≤ n) (hE : Supported E (Letter n) p)
    (hb : height p E = b) :
    Nat.card (NormGroup E) = n * (size p b * localSize p n b) := by
  rw [normalizer_formula hE hb,central_factor hn (order_dvd hE hb),localSize]
  ac_rfl

theorem same_rank_conjugate (hE : Supported E (Letter n) p)
    (hR : Supported R (Letter n) p) (hb : height p E = height p R) :
    Conjugate E R :=
  Small.FreeAction.conjugate hE hR (by rw [card_height hE,card_height hR,hb])

theorem transporter_mass (hn : 1 ≤ n) (hE : Supported E (Letter n) p)
    (hR : Supported R (Letter n) p) (he : height p E = b) (hr : height p R = b) :
    (transporter E R).card = n * (size p b * localSize p n b) :=
  (transporter_card (same_rank_conjugate hE hR (he.trans hr.symm))).trans
    (normalizer_mass hn hE he)

theorem ambient_stratum (hE : Supported E (Letter n) p) (hb : height p E = b) :
    n.factorial =
      (stratum p (Sn n) (Letter n) b).card * Nat.card (NormGroup E) := by
  have hmap : Set.MapsTo (fun g => move g E) ↑(univ : Finset (Sn n))
      ↑(stratum p (Sn n) (Letter n) b) := fun g _ =>
    mem_stratum.mpr ⟨(move_conjugate g E).supported hE,
      ((move_conjugate g E).level p).trans hb⟩
  have he (R : Subgroup (Sn n)) (hr : R ∈ stratum p (Sn n) (Letter n) b) :
      (univ.filter fun g : Sn n => move g E = R).card = Nat.card (NormGroup E) := by
    obtain ⟨hR,hr'⟩ := mem_stratum.mp hr
    exact transporter_card (same_rank_conjugate hE hR (hb.trans hr'.symm))
  rw [← symmetric_card, Nat.card_eq_fintype_card, ← card_univ,card_eq_sum_card_fiberwise hmap,
    sum_congr rfl he,sum_const,smul_eq_mul]

theorem symmetric_free_count (hn : 1 ≤ n) (hE : Supported E (Letter n) p)
    (hb : height p E = b) :
    actionCount p b (Sn n) (Letter n) * centralOrder p n b = n.factorial := by
  let := letter_nonempty hn
  rw [free_count, ambient_stratum hE hb, normalizer_formula hE hb, mul_assoc]

end
end CommutingLifts.LieVertices.Counting
