module
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# One-rank extensions in a free elementary subgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Marks

open Subgroup

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {V Q : Subgroup G} {p : ℕ} [Fact p.Prime]

structure FreeElementary (p : ℕ) (X : Type) [MulAction G X] (Q : Subgroup G) : Prop where
  abelian : ∀ x ∈ Q, ∀ y ∈ Q, x*y = y*x
  exponent : ∀ x ∈ Q, x^p = 1
  free : ∀ x ∈ Q, ∀ i : X, x • i = i → x = 1

omit [Fintype G] [Fact p.Prime] in
theorem FreeElementary.down (h : FreeElementary p X Q) (hv : V ≤ Q) :
    FreeElementary p X V :=
  ⟨fun x hx y hy => h.abelian x (hv hx) y (hv hy),
   fun x hx => h.exponent x (hv hx), fun x hx => h.free x (hv hx)⟩

def rk (p : ℕ) (Q : Subgroup G) := Nat.log p (Nat.card Q)

theorem FreeElementary.size (h : FreeElementary p X Q) : Nat.card Q = p ^ rk p Q := by
  have hp : IsPGroup p Q := isPGroup_iff_pow_pow_eq_one.mpr fun x =>
    ⟨1, by rw [pow_one]; exact Subtype.ext (h.exponent _ x.property)⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hp
  rw [rk, ha, Nat.log_pow (Fact.out : Nat.Prime p).one_lt]

theorem FreeElementary.rank_lt (h : FreeElementary p X Q) (hv : V < Q) : rk p V < rk p Q := by
  apply (Nat.pow_lt_pow_iff_right (Fact.out : Nat.Prime p).one_lt).mp
  rw [← h.size, ← (h.down hv.le).size]
  exact lt_of_not_ge fun he => hv.ne (Subgroup.eq_of_le_of_card_ge hv.le he)

omit [Fintype G] in
theorem FreeElementary.span_size (h : FreeElementary p X Q) (hv : V ≤ Q)
    {x : G} (hx : x ∈ Q) (hn : x ∉ V) :
    Nat.card ↥(V ⊔ zpowers x) = p * Nat.card V := by
  let T := V.subgroupOf Q
  let u : Q := ⟨x, hx⟩
  let _ : T.Normal := ⟨by
    intro n hn g
    have he : g * n = n * g := Subtype.ext (h.abelian _ g.property _ n.property)
    rwa [he, mul_inv_cancel_right]⟩
  have ho : orderOf u = p := orderOf_eq_prime (Subtype.ext (h.exponent _ hx))
    (fun hu => hn (show x ∈ V from (show x = 1 from congrArg Subtype.val hu).symm ▸ V.one_mem))
  have hi : T.relIndex (zpowers u) = p := by
    have hd := T.relIndex_dvd_card (zpowers u)
    rw [Nat.card_zpowers, ho] at hd
    rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd _ hd with ht | ht
    · exact (hn (show u ∈ T from zpowers_le.mp (relIndex_eq_one.mp ht))).elim
    · exact ht
  have hc := T.relIndex_mul_card (T ⊔ zpowers u)
  rw [relIndex_sup_left, hi, inf_eq_left.mpr le_sup_left] at hc
  have htop := card_map_of_injective (K := T ⊔ zpowers u) Q.subtype_injective
  have hbot := card_map_of_injective (K := T) Q.subtype_injective
  dsimp only [T] at htop hbot
  rw [Subgroup.map_sup, map_subgroupOf_eq_of_le hv, MonoidHom.map_zpowers] at htop
  rw [map_subgroupOf_eq_of_le hv] at hbot
  exact htop.trans (hc.symm.trans (congrArg (p * ·) hbot.symm))

def oneStep (p : ℕ) (V U : Subgroup G) : Prop := V ≤ U ∧ Nat.card U = p * Nat.card V

theorem FreeElementary.next_rank (h : FreeElementary p X Q) (hv : oneStep p V Q) :
    rk p Q = rk p V + 1 := by
  apply Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le
  change p ^ rk p Q = p ^ (rk p V + 1)
  rw [← h.size, pow_succ', ← (h.down hv.1).size, hv.2]

def elements (Q : Subgroup G) : Finset G := univ.filter (· ∈ Q)

lemma size_elements (Q : Subgroup G) : (elements Q).card = Nat.card Q := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (· ∈ Q)).symm

theorem size_diff (h : V ≤ Q) : (elements Q \ elements V).card = Nat.card Q - Nat.card V := by
  have hs : elements V ⊆ elements Q := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, h (mem_filter.mp hx).2⟩
  rw [card_sdiff_of_subset hs, size_elements, size_elements]

theorem FreeElementary.one_step_count (h : FreeElementary p X Q) (hv : V ≤ Q)
    (C : Finset (Subgroup G)) (hc : ∀ U, U ∈ C ↔ oneStep p V U ∧ U ≤ Q) :
    C.card * (p-1) = p ^ (rk p Q - rk p V) - 1 := by
  let f := fun x : G => V ⊔ zpowers x
  have hm : Set.MapsTo f ↑(elements Q \ elements V) ↑C := by
    intro x hx
    have ha : x ∈ Q ∧ x ∉ V := by simpa [elements] using hx
    exact (hc _).mpr ⟨⟨le_sup_left, h.span_size hv ha.1 ha.2⟩,
      sup_le hv (zpowers_le.mpr ha.1)⟩
  have hf (U : Subgroup G) (hu : U ∈ C) :
      ((elements Q \ elements V).filter fun x => f x = U) = elements U \ elements V := by
    obtain ⟨⟨hvu, hsize⟩, huq⟩ := (hc U).mp hu
    ext x
    simp only [elements, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx, hn⟩, rfl⟩
      exact ⟨(le_sup_right : zpowers x ≤ f x) (mem_zpowers x), hn⟩
    · rintro ⟨hx, hn⟩
      refine ⟨⟨huq hx, hn⟩, eq_of_le_of_card_ge (sup_le hvu (zpowers_le.mpr hx)) ?_⟩
      rw [h.span_size hv (huq hx) hn, hsize]
  have he := card_eq_sum_card_fiberwise hm
  have hf' (U : Subgroup G) (hu : U ∈ C) :
      ((elements Q \ elements V).filter fun x => f x = U).card = (p-1) * Nat.card V := by
    have h1 := ((hc U).mp hu).1
    rw [hf U hu, size_diff h1.1, h1.2, Nat.sub_mul, one_mul]
  rw [size_diff hv, sum_congr (s₂ := C) rfl hf', sum_const, smul_eq_mul, ← mul_assoc] at he
  have hle : rk p V ≤ rk p Q := by
    rcases hv.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (h.rank_lt hlt).le
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := V))
  rw [← he, Nat.sub_mul, one_mul, (h.down hv).size, ← pow_add, Nat.sub_add_cancel hle, h.size]

end Marks

end LieVertices

end
end CommutingLifts
