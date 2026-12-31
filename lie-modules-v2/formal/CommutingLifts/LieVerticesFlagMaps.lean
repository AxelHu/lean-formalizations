module
public import CommutingLifts.LieVerticesComplementFlags

/-!
# Transport of flags, ranks and signed incidence numbers by order embeddings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [PartialOrder D] {l r : D}

namespace Send

variable {E : Type} [PartialOrder E] {u v : E}
    (f : D ↪o E) (fl : f l = u) (fr : f r = v)

def send (f : D ↪o E) (fl : f l = u) (fr : f r = v) (x : Chain l r) : Chain u v := by
  refine ⟨x.val.map f.toEmbedding,fl ▸ mem_map_of_mem _ x.property.first,
    fr ▸ mem_map_of_mem _ x.property.last,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨ha₁,ha₂⟩ := x.property.within _ ha
    rw [← fl,← fr]
    exact ⟨f.monotone ha₁,f.monotone ha₂⟩
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
    exact (x.property.total _ ha _ hb).imp (fun h => f.monotone h) (fun h => f.monotone h)

theorem injective : Function.Injective (send f fl fr) :=
  fun _ _ he => Subtype.ext (map_injective f.toEmbedding (congrArg Subtype.val he))

theorem mem (x : Chain l r) (i : D) :
    f i ∈ (send f fl fr x).val ↔ i ∈ x.val := mem_map' f.toEmbedding

theorem subset (x y : Chain l r) :
    (send f fl fr x).val ⊆ (send f fl fr y).val ↔ x.val ⊆ y.val := map_subset_map

theorem preserves_rank (x : Chain l r) : rank (send f fl fr x) = rank x := by
  simp [rank,send]

theorem positions (s : Finset D) (i : D) :
    position (s.map f.toEmbedding) (f i) = position s i := by
  rw [position,filter_map,card_map,position]
  congr 1
  exact filter_congr fun j _ => f.lt_iff_lt

theorem inserted {i : D} {x y : Chain l r} (h : Inserted i x y) :
    Inserted (f i) (send f fl fr x) (send f fl fr y) :=
  ⟨mt (mem f fl fr x i).mp h.1,(map_insert f.toEmbedding i x.val).symm.trans
    (congrArg (map f.toEmbedding) h.2)⟩

theorem flips {i : D} {x y : Chain l r} (h : Flip i x y) :
    Flip (f i) (send f fl fr x) (send f fl fr y) :=
  h.imp (inserted f fl fr) (inserted f fl fr)

theorem adds (x y : Chain l r) :
    Adds (send f fl fr x).val (send f fl fr y).val ↔ Adds x.val y.val := by
  constructor
  · rintro ⟨i,hi,he⟩
    have hm : i ∈ (send f fl fr y).val := he ▸ mem_insert_self _ _
    obtain ⟨a,_,rfl⟩ := mem_map.mp hm
    refine ⟨a,mt (mem f fl fr x a).mpr hi,map_injective f.toEmbedding ?_⟩
    rw [map_insert]
    exact he
  · rintro ⟨i,hi⟩
    exact ⟨f i,inserted f fl fr (i := i) (x := x) (y := y) hi⟩

theorem differential (K : Type) [Field K] (x y : Chain l r) :
    coboundary K u v (send f fl fr x) (send f fl fr y) = coboundary K l r x y := by
  change incidence K _ _ = incidence K _ _
  by_cases hh : Adds y.val x.val
  · obtain ⟨i,hi,he⟩ := hh
    have h := inserted f fl fr (x := y) (y := x) (i := i) ⟨hi,he⟩
    rw [incidence_at K h.1 h.2,incidence_at K hi he]
    exact congrArg ((-1 : K) ^ ·) (positions f y.val i)
  · have hn := mt (adds f fl fr y x).mp hh
    rw [not_ne_iff.mp (mt (incidence_ne K).mp hn),not_ne_iff.mp (mt (incidence_ne K).mp hh)]

theorem range (y : Chain u v) (h : ∀ i ∈ y.val, ∃ a, f a = i) :
    ∃ x : Chain l r, send f fl fr x = y := by
  let s := y.val.preimage f f.injective.injOn
  have hs (i) : i ∈ s ↔ f i ∈ y.val := mem_preimage
  have hv : Valid l r s := by
    refine ⟨(hs _).mpr (fl.symm ▸ y.property.first),
      (hs _).mpr (fr.symm ▸ y.property.last),?_,?_⟩
    · intro i hi
      obtain ⟨ha,hb⟩ := y.property.within _ ((hs _).mp hi)
      rw [← fl] at ha
      rw [← fr] at hb
      exact ⟨f.le_iff_le.mp ha,f.le_iff_le.mp hb⟩
    · exact fun i hi j hj => (y.property.total _ ((hs _).mp hi)
        _ ((hs _).mp hj)).imp f.le_iff_le.mp f.le_iff_le.mp
  refine ⟨⟨s,hv⟩,Subtype.ext ?_⟩
  ext i
  change i ∈ s.map f.toEmbedding ↔ i ∈ y.val
  rw [mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (hs _).mp ha
  · intro hi
    obtain ⟨a,rfl⟩ := h i hi
    exact ⟨a,(hs _).mpr hi,rfl⟩

end Send
end Flags

end LieVertices

end
end CommutingLifts
