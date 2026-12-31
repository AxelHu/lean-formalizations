module
public import CommutingLifts.LieVerticesCountingFlags

/-!
# Exact stopping mass at an actual subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin

variable {n p b : ℕ} {E D T : Subgroup (Sn n)} {V : Subgroup T}

def continues (E D : Subgroup (Sn n)) (V : Subgroup T) :=
  (transporter E (liftSub V)).filter (fun g => move g D ≤ T)

def stops (E D : Subgroup (Sn n)) (V : Subgroup T) :=
  (transporter E (liftSub V)).filter (fun g => ¬ move g D ≤ T)

@[simp] theorem mem_continues {g : Sn n} :
    g ∈ continues E D V ↔ move g E = liftSub V ∧ move g D ≤ T := by
  rw [continues,mem_filter,mem_transporter]

@[simp] theorem mem_stops {g : Sn n} :
    g ∈ stops E D V ↔ move g E = liftSub V ∧ ¬ move g D ≤ T := by
  rw [stops,mem_filter,mem_transporter]

theorem stop_partition (E D : Subgroup (Sn n)) (V : Subgroup T) :
    (continues E D V).card + (stops E D V).card = (transporter E (liftSub V)).card :=
  card_filter_add_card_filter_not _

variable [hp : Fact p.Prime]

theorem continues_mass (hn : 1 ≤ n) (hD : Supported D (Letter n) p) (he : E ≤ D)
    (hE : height p E = b) (hd : height p D = b + 1) (hV : height p V = b) :
    (continues E D V).card =
      (nextLevel p (Letter n) V).card *
        (n * (size p b * ((p-1) * localSize p n (b+1)))) := by
  have hs (g : Sn n) (hg : g ∈ continues E D V) :
      ∃ R ∈ nextLevel p (Letter n) V, move g D = liftSub R := by
    obtain ⟨hx,hy⟩ := mem_continues.mp hg
    let R := (move g D).subgroupOf T
    have hR : liftSub R = move g D := lift_restrict hy
    have hr : Supported R (Letter n) p :=
      lift_supported.mp (hR.symm ▸ (move_conjugate g D).supported hD)
    have hv : V ≤ R := lift_order.mp (by rw [← hx,hR]; exact (move_le g).mpr he)
    have ht : height p R = height p V + 1 := by
      rw [← lift_height p R,hR,(move_conjugate g D).level,hd,hV]
    exact ⟨R,mem_nextLevel.mpr ⟨hr,(height_step hr hv).mpr ht⟩,hR.symm⟩
  have hf (R : Subgroup T) (hr : R ∈ nextLevel p (Letter n) V) :
      ((continues E D V).filter (fun g => move g D = liftSub R)).card =
        n * (size p b * ((p-1) * localSize p n (b+1))) := by
    have heq : ((continues E D V).filter (fun g => move g D = liftSub R)) =
        pair E D (liftSub V) (liftSub R) := by
      ext g
      rw [mem_filter,mem_continues,mem_pair]
      exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,h.1.le.trans (lift_le R)⟩,h.1⟩⟩
    obtain ⟨hR,hvr,_⟩ := mem_nextLevel.mp hr
    rw [heq]
    exact pair_mass hn hD he hE hd (lift_supported.mpr hR)
      (by rw [lift_height,height_next hr,hV]) (lift_order.mpr hvr) ((lift_height p V).trans hV)
  rw [sum_images D _ _ hs,sum_congr rfl hf,sum_const,smul_eq_mul]

variable {w : Subgroup T → ℕ}

theorem stop_mass (hn : 1 ≤ n) (hD : Supported D (Letter n) p) (he : E ≤ D)
    (hE : height p E = b) (hd : height p D = b + 1)
    (hv : Supported V (Letter n) p) (hV : height p V = b)
    (h : Triangular p (Letter n) w (localSize p n)) :
    (stops E D V).card = n * (w V * size p b) := by
  have ht := stop_partition E D V
  rw [continues_mass hn hD he hE hd hV,
    transporter_mass hn (supported_down hD he) (lift_supported.mpr hv) hE
      ((lift_height p V).trans hV)] at ht
  have hw := one_step h hv
  rw [hV] at hw
  rw [hw] at ht
  exact Nat.add_left_cancel (ht.trans (by ring))

theorem terminal_mass (hn : 1 ≤ n) (hE : Supported E (Letter n) p)
    (hb : height p E = b) (hd : ¬p^(b+1) ∣ n)
    (hv : Supported V (Letter n) p) (hV : height p V = b)
    (h : Triangular p (Letter n) w (localSize p n)) :
    (transporter E (liftSub V)).card = n * (w V * size p b) := by
  have hw := one_step h hv
  rw [hV,localSize_not_dvd hd,mul_zero,add_zero] at hw
  rw [transporter_mass hn hE (lift_supported.mpr hv) hb ((lift_height p V).trans hV),
    hw,mul_comm (size p b)]

end
end CommutingLifts.LieVertices.Counting
