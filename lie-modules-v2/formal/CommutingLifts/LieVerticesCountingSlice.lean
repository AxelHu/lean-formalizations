module
public import CommutingLifts.LieVerticesCountingIntervals

/-!
# Splitting the proper subgroup sum by one hyperplane
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {V R Q H E : Subgroup G} {p : ℕ} [hp : Fact p.Prime]

def outside (p : ℕ) (X : Type) [MulAction G X] (V H E : Subgroup G) :=
  (proper p X V E).filter (fun Q => ¬ Q ≤ H)

theorem cut_lt (hE : Supported E X p) (he : height p E = height p H + 1)
    (hq : Q ∈ outside p X V H E) :
    H ⊓ Q < H := by
  obtain ⟨hq',hn⟩ := mem_filter.mp hq
  have hqe := ((mem_proper hE).mp hq').2
  refine lt_of_le_of_ne inf_le_left fun e => ?_
  have hl : H < Q := lt_of_le_of_ne (inf_eq_left.mp e) (fun h => hn h.ge)
  have := height_lt hE hqe
  have := height_lt (supported_down hE hqe.le) hl
  omega

theorem cut_maps (hE : Supported E X p) (hh : H < E) (hv : V ≤ H)
    (he : height p E = height p H + 1) (Q : Subgroup G)
    (hq : Q ∈ outside p X V H E) :
    H ⊓ Q ∈ proper p X V H :=
  (mem_proper (supported_down hE hh.le)).mpr
    ⟨le_inf hv ((mem_proper hE).mp (mem_filter.mp hq).1).1, cut_lt hE he hq⟩

theorem cut_fibre (hE : Supported E X p) (hh : H < E)
    (he : height p E = height p H + 1) (hr : R ∈ proper p X V H) :
    ((outside p X V H E).filter (fun Q => H ⊓ Q = R)) =
      below p X R E \ below p X R H := by
  have hH := supported_down hE hh.le
  obtain ⟨hv,hlt⟩ := (mem_proper hH).mp hr
  ext Q
  rw [mem_filter, outside, mem_filter, mem_proper hE, mem_sdiff, mem_below hE,
    mem_below hH]
  constructor
  · rintro ⟨⟨⟨_,hq⟩, hn⟩,rfl⟩
    exact ⟨⟨cut_step hE hh.le he hq.le hn, hq.le⟩,fun h => hn h.2⟩
  · rintro ⟨⟨hs,hq⟩,ht⟩
    have hn : ¬ Q ≤ H := fun hh' => ht ⟨hs,hh'⟩
    have hQ := supported_down hE hq
    have hu := cut_step hE hh.le he hq hn
    have h₁ := (height_step hQ hs.1).mp hs
    have h₂ := (height_step hQ hu.1).mp hu
    have h₃ := height_lt hH hlt
    have hrq : H ⊓ Q = R := by
      refine (Subgroup.eq_of_le_of_card_ge (le_inf hlt.le hs.1) ?_).symm
      rw [card_height (supported_down hH inf_le_left), card_height (supported_down hH hlt.le),
        show height p (H ⊓ Q : Subgroup G) = height p R by omega]
    have ht' : Q < E := lt_of_le_of_ne hq (by rintro rfl; omega)
    exact ⟨⟨⟨hv.trans hs.1,ht'⟩,hn⟩,hrq⟩

/-- The codimension of an outside term is the same in the cut interval. -/
theorem sum_outside (hE : Supported E X p) (hh : H < E) (hv : V ≤ H)
    (he : height p E = height p H + 1) (f : ℕ → ℤ) :
    (∑ Q ∈ outside p X V H E, f (height p E - height p Q)) =
    ∑ R ∈ proper p X V H,
      (p : ℤ) ^ (height p H - height p R) * f (height p H - height p R) := by
  rw [← sum_fiberwise_of_maps_to (cut_maps hE hh hv he)]
  apply sum_congr rfl
  intro R hr
  have hrh := ((mem_proper (supported_down hE hh.le)).mp hr).2.le
  rw [cut_fibre hE hh he hr]
  have hv' (Q : Subgroup G) (hq : Q ∈ below p X R E \ below p X R H) :
      f (height p E - height p Q) = f (height p H - height p R) := by
    have hq' := height_next (mem_filter.mp (mem_sdiff.mp hq).1).1
    rw [he, hq', Nat.add_sub_add_right]
  rw [sum_congr rfl hv', sum_const, outside_count hE hh.le he hrh, nsmul_eq_mul, Nat.cast_pow]

/-- Uniform hyperplane recursion, used for both incidence and source coefficients. -/
theorem sum_cut (hE : Supported E X p) (hh : H < E) (hv : V ≤ H)
    (he : height p E = height p H + 1) (f : ℕ → ℤ) :
    (∑ Q ∈ proper p X V E, f (height p E - height p Q)) =
    f 1 + ∑ R ∈ proper p X V H,
      (f (height p H - height p R + 1) +
        (p : ℤ) ^ (height p H - height p R) * f (height p H - height p R)) := by
  have hH := supported_down hE hh.le
  have hs : (proper p X V E).filter (· ≤ H) = insert H (proper p X V H) := by
    ext Q
    rw [mem_filter, mem_proper hE, mem_insert, mem_proper hH]
    constructor
    · rintro ⟨⟨hq,_⟩,hle⟩
      rcases hle.eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hq,h⟩
    · rintro (rfl | ⟨hq,hl⟩)
      · exact ⟨⟨hv,hh⟩,le_rfl⟩
      · exact ⟨⟨hq,hl.trans hh⟩,hl.le⟩
  have hn : H ∉ proper p X V H := fun h => lt_irrefl _ ((mem_proper hH).mp h).2
  have ha := sum_outside hE hh hv he f
  unfold outside at ha
  rw [← sum_filter_add_sum_filter_not (proper p X V E) (fun Q => Q ≤ H), hs, ha,
    sum_insert hn, add_assoc, ← sum_add_distrib, he, Nat.add_sub_cancel_left]
  congr 1
  apply sum_congr rfl
  intro R hr
  rw [Nat.succ_sub (height_le hH ((mem_proper hH).mp hr).2.le)]

end
end CommutingLifts.LieVertices.Counting
