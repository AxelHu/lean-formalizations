module

public import CommutingLifts.LieVerticesAffineRegularPack

/-!
# The ordinary chamber pairing annihilates every flag coboundary
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module OrderDual
namespace View

variable {P D : Type} [Lattice P] [BoundedOrder P] [Geometry P]
    [Lattice D] [BoundedOrder D] (d : P ≃o Dᵒᵈ)
    {a b c t : List P} {x y : P}

theorem erase (ht : Complete t) {s : Flags.Full D}
    (h : Flags.Adds s.val (pack d t)) :
    ∃ a x v b, t = a ++ x :: v :: b ∧ s.val = pack d (a ++ v :: b) := by
  obtain ⟨i,hi,he⟩ := h
  have hm : i ∈ pack d t := he ▸ mem_insert_self _ _
  rcases (mem_pack d).mp hm with rfl|⟨x,hx,rfl⟩
  · exact (hi s.property.last).elim
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  cases b with
  | nil =>
    have hh : x = ⊤ := ht.cone_end
    rw [hh,tag_top] at hi
    exact (hi s.property.first).elim
  | cons v b =>
    refine ⟨a,x,v,b,rfl,?_⟩
    have hh := congrArg (fun t => Finset.erase t (tag d x)) he
    rw [← add d] at hh
    exact (erase_insert hi).symm.trans (hh.trans (erase_insert (missing d ht)))

theorem complete (ha : Complete (a ++ x :: b)) (ht : Complete t)
    (h : pack d (a++b) ⊆ pack d t) : ∃ y, t = a ++ y :: b := by
  apply ha.insert_at ht
  intro z hz
  have hh : z ∈ a ++ x :: b := by
    rw [List.mem_append] at hz
    exact List.mem_append.mpr (hz.imp_right (List.mem_cons_of_mem _))
  exact mem_word d ha hh (h ((mem_pack d).mpr (.inr ⟨z,hz,rfl⟩)))

variable [Fintype P] {K : Type} [Field K]

def write (K : Type) [Field K] : B K (⊤ : P) →ₗ[K] (Flags.Full D → K) where
  toFun f s :=
    if h : ∃ t, Complete t ∧ pack d t = s.val then f.val h.choose else 0
  map_add' _ _ := by
    funext s
    rw [Pi.add_apply]
    split
    · rfl
    · simp
  map_smul' _ _ := by
    funext s
    rw [Pi.smul_apply]
    split
    · rfl
    · simp

theorem write_at (f : B K (⊤ : P)) (ha : Complete a) (s : Flags.Full D)
    (he : pack d a = s.val) : write d K f s = f.val a := by
  have h : ∃ t, Complete t ∧ pack d t = s.val := ⟨a,ha,he⟩
  change (if h : ∃ t, Complete t ∧ pack d t = s.val then f.val h.choose else 0) = _
  rw [dite_eq_left h,pack_inj d h.choose_spec.1 ha (h.choose_spec.2.trans he.symm)]

theorem support {f : B K (⊤ : P)} {s : Flags.Full D} (hn : write d K f s ≠ 0) :
    ∃ t, Complete t ∧ pack d t = s.val := by
  by_contra hh
  exact hn (dite_eq_right hh)

variable [Fintype D]

theorem panel (f : B K (⊤ : P)) (hc : Complete (a ++ x :: b)) :
    (∑ s : Flags.Full D, Flags.incidence K s.val (pack d (a++b)) * write d K f s) =
      ∑ y, (-1 : K)^b.length * f.val (a ++ y :: b) := by
  have hf : Interior ⊤ ⊥ f.val := f.property
  apply partial_sum (fun s y => Complete (a ++ y :: b) ∧ pack d (a ++ y :: b) = s.val)
  · intro s hn
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨t,ht,he⟩ := support d hv
    have h := ((Flags.incidence_ne K).mp hu).sub
    rw [← he] at h
    obtain ⟨y,rfl⟩ := complete d hc ht h
    exact ⟨y,ht,he⟩
  · intro y hn
    have h := hf.support (mul_ne_zero_iff.mp hn).2
    exact ⟨⟨_,valid d h⟩,h,rfl⟩
  · intro s y z hy hz
    have he := pack_inj d hy.1 hz.1 (hy.2.trans hz.2.symm)
    exact (List.cons.inj (List.append_cancel_left he)).1
  · exact fun _ _ _ hs ht => Subtype.ext (hs.2.symm.trans ht.2)
  · intro s y hy
    rw [write_at d f hy.1 s hy.2,← hy.2,sign d K hy.1]

theorem boundary (f : B K (⊤ : P)) (t : Flags.Full D) :
    (∑ s : Flags.Full D, Flags.incidence K s.val t.val * write d K f s) = 0 := by
  have hf : Interior ⊤ ⊥ f.val := f.property
  by_contra hn
  obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hs
  obtain ⟨u,ht,he⟩ := support d hv
  have h := (Flags.incidence_ne K).mp hu
  rw [← he] at h
  obtain ⟨a,x,v,b,rfl,he'⟩ := erase d ht (s := t) h
  rw [he',panel d f ht,← mul_sum,hf.panel,mul_zero] at hn
  exact hn rfl

end View

end
end CommutingLifts.LieVertices.AffineRegular
