module
public import CommutingLifts.LieVerticesCountingFamily

/-!
# Covers in a supported interval and sections by a hyperplane
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Subgroup

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {V R Q H E : Subgroup G} {p : ℕ}

def below (p : ℕ) (X : Type) [MulAction G X] (V E : Subgroup G) :=
  (nextLevel p X V).filter (· ≤ E)

def proper (p : ℕ) (X : Type) [MulAction G X] (V E : Subgroup G) :=
  (family p G X).filter (fun Q => V ≤ Q ∧ Q < E)

theorem mem_below (hE : Supported E X p) :
    Q ∈ below p X V E ↔ Marks.oneStep p V Q ∧ Q ≤ E := by
  rw [below, mem_filter, mem_nextLevel]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨supported_down hE h.2,h.1⟩,h.2⟩⟩

theorem mem_proper (hE : Supported E X p) :
    Q ∈ proper p X V E ↔ V ≤ Q ∧ Q < E := by
  rw [proper, mem_filter, mem_family]
  exact ⟨And.right,fun h => ⟨supported_down hE h.2.le,h⟩⟩

variable [hp : Fact p.Prime]

theorem below_card (hE : Supported E X p) (hv : V ≤ E) :
    (below p X V E).card * (p-1) = p ^ (height p E - height p V) - 1 :=
  (supported_iff.mp hE).one_step_count hv _ (fun _ => mem_below hE)

theorem height_step (hQ : Supported Q X p) (h : V ≤ Q) :
    Marks.oneStep p V Q ↔ height p Q = height p V + 1 := by
  refine ⟨fun ht => (supported_iff.mp hQ).next_rank ht, fun ht => ⟨h,?_⟩⟩
  rw [card_height hQ, ht, pow_succ', ← card_height (supported_down hQ h)]

theorem exists_hyperplane (hE : Supported E X p) (hv : V < E) :
    ∃ H, V ≤ H ∧ H < E ∧ height p E = height p H + 1 := by
  have hv' : V ∈ proper p X V E := (mem_proper hE).mpr ⟨le_rfl,hv⟩
  obtain ⟨H,hH,hm⟩ := exists_max_image (proper p X V E)
    (fun Q => height p Q) ⟨V,hv'⟩
  obtain ⟨hVH,hHE⟩ := (mem_proper hE).mp hH
  refine ⟨H,hVH,hHE,?_⟩
  have hcount := below_card hE hHE.le
  have hr := height_lt hE hHE
  have hpow : 1 < p ^ (height p E - height p H) :=
    one_lt_pow₀ hp.out.one_lt (by omega)
  obtain ⟨Q,hQ⟩ := card_pos.mp (show 0 < (below p X H E).card by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at hcount
    omega)
  obtain ⟨h1,h2⟩ := (mem_below hE).mp hQ
  have hq := (height_step (supported_down hE h2) h1.1).mp h1
  rcases h2.eq_or_lt with rfl | hlt
  · exact hq
  · have := hm Q ((mem_proper hE).mpr ⟨hVH.trans h1.1,hlt⟩)
    change height p Q ≤ height p H at this
    omega

theorem cut_step (hE : Supported E X p) (hh : H ≤ E)
    (he : height p E = height p H + 1) (hq : Q ≤ E) (hn : ¬ Q ≤ H) :
    Marks.oneStep p (H ⊓ Q) Q := by
  have hidx : H.relIndex E = p := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    have h := H.relIndex_mul_card E
    rw [inf_eq_left.mpr hh] at h
    exact h.trans ((height_step hE hh).mpr he).2
  have hle : H.relIndex Q ≤ p :=
    (relIndex_le_of_le_right hq (hidx.symm ▸ hp.out.ne_zero)).trans_eq hidx
  have hl : H ⊓ Q < Q :=
    lt_of_le_of_ne inf_le_right (fun e => hn (e ▸ inf_le_left))
  have hQ := supported_down hE hq
  have hr := height_lt hQ hl
  refine ⟨hl.le,le_antisymm ?_ ?_⟩
  · rw [← H.relIndex_mul_card Q]
    exact Nat.mul_le_mul_right _ hle
  · rw [card_height (supported_down hQ hl.le), card_height hQ, ← pow_succ']
    exact Nat.pow_le_pow_right hp.out.pos hr

theorem outside_count (hE : Supported E X p) (hh : H ≤ E)
    (he : height p E = height p H + 1) (hr : R ≤ H) :
    (below p X R E \ below p X R H).card = p ^ (height p H - height p R) := by
  have ht := supported_down hE hh
  have hs : below p X R H ⊆ below p X R E := by
    intro Q hQ
    exact mem_filter.mpr ⟨(mem_filter.mp hQ).1, (mem_filter.mp hQ).2.trans hh⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.out.one_lt)
  rw [card_sdiff_of_subset hs, Nat.sub_mul, below_card hE (hr.trans hh),
    below_card ht hr, he, Nat.succ_sub (height_le ht hr), pow_succ, Nat.mul_sub, mul_one]
  have : 1 ≤ p ^ (height p H - height p R) := Nat.one_le_pow _ _ hp.out.pos
  omega

end
end CommutingLifts.LieVertices.Counting
