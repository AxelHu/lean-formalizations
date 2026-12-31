module
public import CommutingLifts.LieVerticesCountingActions

/-!
# Free elements of prime order and the rank-one count
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Subgroup MulAction

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {p : ℕ} [hp : Fact p.Prime] {V : Subgroup G}

theorem prime_generator (h : Nat.card V = p) {g : G} (hg : g ∈ V) (hne : g ≠ 1) :
    zpowers g = V := by
  have hl := zpowers_le.mpr hg
  have hd := card_dvd_of_le hl
  rw [h,Nat.card_zpowers] at hd
  have he := (hp.out.eq_one_or_self_of_dvd _ hd).resolve_left
    (fun ht => hne (orderOf_eq_one_iff.mp ht))
  exact eq_of_le_of_card_ge hl (by rw [Nat.card_zpowers,he,h])

def freeElements (p : ℕ) (G X : Type) [Group G] [Fintype G] [MulAction G X] :=
  univ.filter (fun g : G => g ^ p = 1 ∧ ∀ x : X, g • x ≠ x)

omit hp in
@[simp] theorem mem_freeElements {g : G} :
    g ∈ freeElements p G X ↔ g ^ p = 1 ∧ ∀ x : X, g • x ≠ x := by
  simp [freeElements]

theorem generator_supported [Nonempty X] {g : G} (hg : g ∈ freeElements p G X) :
    zpowers g ∈ stratum p G X 1 := by
  obtain ⟨he,hf⟩ := mem_freeElements.mp hg
  have hn : g ≠ 1 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    intro h
    exact hf x (by rw [h,one_smul])
  have hc : Nat.card (zpowers g) = p :=
    (Nat.card_zpowers g).trans (orderOf_eq_prime he hn)
  have hi := isCyclic_of_prime_card hc
  let := IsCyclic.commGroup (α := zpowers g)
  refine mem_stratum.mpr ⟨⟨fun _ _ => mul_comm _ _,?_,?_⟩,?_⟩
  · intro u
    rw [← hc]
    exact pow_card_eq_one'
  · intro u x hx
    by_contra h
    have hn' : u.val ≠ 1 := fun hu => h (Subtype.ext hu)
    have heq := prime_generator hc u.property hn'
    have hh : zpowers u.val ≤ stabilizer G x :=
      zpowers_le.mpr (mem_stabilizer_iff.mpr hx)
    rw [heq] at hh
    exact hf x (mem_stabilizer_iff.mp (hh (mem_zpowers g)))
  · change Nat.log p (Nat.card (zpowers g)) = 1
    rw [hc]
    simpa using (Nat.log_pow hp.out.one_lt 1)

theorem generators_fibre (hV : V ∈ stratum p G X 1) :
    ((freeElements p G X).filter (fun g => zpowers g = V)) =
      (Marks.elements V).erase 1 := by
  obtain ⟨hv,hb⟩ := mem_stratum.mp hV
  have hc := card_height hv
  rw [hb,pow_one] at hc
  have h := supported_iff.mp hv
  ext g
  rw [mem_filter,mem_freeElements, mem_erase, Marks.elements, mem_filter]
  constructor
  · rintro ⟨⟨_,hf⟩,rfl⟩
    have hn : g ≠ 1 := by
      intro he
      rw [he,Nat.card_zpowers,orderOf_one] at hc
      exact hp.out.ne_one hc.symm
    exact ⟨hn,mem_univ _,mem_zpowers _⟩
  · rintro ⟨hn,_,hg⟩
    exact ⟨⟨h.exponent _ hg, fun x hx => hn (h.free _ hg x hx)⟩,
      prime_generator hc hg hn⟩

theorem rank_one_count [Nonempty X] (p : ℕ) [Fact p.Prime] :
    actionCount p 1 G X = (freeElements p G X).card := by
  have hm : Set.MapsTo zpowers ↑(freeElements p G X) ↑(stratum p G X 1) :=
    fun g hg => (generator_supported (X := X) (p := p) (g := g) hg : zpowers g ∈ stratum p G X 1)
  have hf (V : Subgroup G) (hV : V ∈ stratum p G X 1) :
      ((freeElements p G X).filter fun g => zpowers g = V).card = p-1 := by
    have hm' : (1 : G) ∈ Marks.elements V := mem_filter.mpr ⟨mem_univ _,V.one_mem⟩
    obtain ⟨hv,hb⟩ := mem_stratum.mp hV
    rw [generators_fibre hV,card_erase_of_mem hm',Marks.size_elements,
      card_height hv,hb,pow_one]
  rw [free_count,card_eq_sum_card_fiberwise hm,sum_congr rfl hf,sum_const,
    smul_eq_mul,size_succ,size_zero]
  simp

end
end CommutingLifts.LieVertices.Counting
