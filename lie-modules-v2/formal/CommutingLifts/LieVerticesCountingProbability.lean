module
public import CommutingLifts.LieVerticesCountingNormalizer

/-!
# Ranks of random conjugates and the dimension-weighted tail
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin Actual

variable {G : Type} [Group G] [Fintype G]

def hit (T E : Subgroup G) : Finset G := univ.filter (fun g => move g E ≤ T)

@[simp] theorem mem_hit {T E : Subgroup G} {g : G} :
    g ∈ hit T E ↔ move g E ≤ T := by simp [hit]

omit [Fintype G] in
/-- Count a set of conjugators by the actual image subgroup inside T. -/
theorem sum_images {T : Subgroup G} (E : Subgroup G)
    (S : Finset G) (C : Finset (Subgroup T))
    (hs : ∀ g ∈ S, ∃ R ∈ C, move g E = liftSub R) :
    S.card = ∑ R ∈ C, (S.filter fun g => move g E = liftSub R).card := by
  let f (g : G) := (move g E).subgroupOf T
  have he (g : G) (hg : g ∈ S) : liftSub (f g) = move g E := by
    obtain ⟨R,_,hR⟩ := hs g hg
    exact lift_restrict (hR.le.trans (lift_le R))
  have hm : Set.MapsTo f ↑S ↑C := by
    intro g hg
    obtain ⟨R,hR,hg'⟩ := hs g hg
    exact (lift_injective ((he g hg).trans hg')).symm ▸ hR
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro R _
  congr 1
  apply filter_congr
  intro g hg
  rw [← he g hg,lift_injective.eq_iff]

def probability (S : Finset G) : ℚ := (S.card : ℚ) / Nat.card G

variable {n p b : ℕ} {E T : Subgroup (Sn n)}

theorem probability_eq (hn : 1 ≤ n) {S : Finset (Sn n)} {d : ℕ}
    (hs : S.card = n * d) :
    probability S = (d : ℚ) / (n-1).factorial := by
  have h0 : n ≠ 0 := by omega
  have h1 : (n : ℚ) ≠ 0 := by exact_mod_cast h0
  have hf : n.factorial = n * (n-1).factorial := by
    have t := Nat.factorial_succ (n-1)
    rwa [Nat.sub_add_cancel hn] at t
  rw [probability,hs,symmetric_card,hf,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_left _ _ h1]

variable [hp : Fact p.Prime]

theorem hit_card (T : Subgroup (Sn n)) (hE : Supported E (Letter n) p)
    (hb : height p E = b) :
    (hit T E).card = (stratum p T (Letter n) b).card * Nat.card (NormGroup E) := by
  have hs (g : Sn n) (hg : g ∈ hit T E) :
      ∃ R ∈ stratum p T (Letter n) b, move g E = liftSub R := by
    have hh := lift_restrict (mem_hit.mp hg)
    have hg' := move_conjugate g E
    refine ⟨_,mem_stratum.mpr ⟨lift_supported.mp ?_,?_⟩,hh.symm⟩
    · rw [hh]
      exact hg'.supported hE
    · rw [← lift_height,hh,hg'.level,hb]
  have hcount (R : Subgroup T) (hr : R ∈ stratum p T (Letter n) b) :
      ((hit T E).filter fun g => move g E = liftSub R).card = Nat.card (NormGroup E) := by
    have he : ((hit T E).filter fun g => move g E = liftSub R) =
        transporter E (liftSub R) := by
      ext g
      rw [mem_filter,mem_hit,mem_transporter]
      exact ⟨And.right,fun h => ⟨h.le.trans (lift_le R),h⟩⟩
    obtain ⟨hR,hr'⟩ := mem_stratum.mp hr
    rw [he]
    exact transporter_card (same_rank_conjugate hE (lift_supported.mpr hR)
      (by rw [lift_height,hr',hb]))
  rw [sum_images E _ _ hs,sum_congr rfl hcount,sum_const,smul_eq_mul]

variable {ι : Type} [Fintype ι] {Q : ι → Subgroup T}

theorem tail_hit (hn : 1 ≤ n) (hE : Supported E (Letter n) p)
    (hb : height p E = b) (h : Copies p (Letter n) Q (localSize p n))
    (hs : ∀ i, Supported (Q i) (Letter n) p) :
    (hit T E).card = n * tailDimension p Q b := by
  rw [hit_card T hE hb,normalizer_mass hn hE hb,h.tail hs]
  ac_rfl

theorem tail_probability (hn : 1 ≤ n) (hE : Supported E (Letter n) p)
    (hb : height p E = b) (h : Copies p (Letter n) Q (localSize p n))
    (hs : ∀ i, Supported (Q i) (Letter n) p) :
    probability (hit T E) = (tailDimension p Q b : ℚ) / (n-1).factorial :=
  probability_eq hn (tail_hit hn hE hb h hs)

end
end CommutingLifts.LieVertices.Counting
