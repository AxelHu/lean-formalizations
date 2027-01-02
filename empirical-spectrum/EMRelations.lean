import EMQuad

/-! # An elementary fourth moment count for slabs -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

def decode (u : ℕ) (d : (ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let ((i,j),k) := d
  match u with
  | 0 => (i,j,k,i+j-k)
  | 1 => (i,k,j,i+k-j)
  | 2 => (i,k,i+k-j,j)
  | 3 => (k,i,j,k+i-j)
  | 4 => (k,i,k+i-j,j)
  | _ => (k,i+j-k,i,j)

def equalSums (s : Finset ℕ) :=
  (s ×ˢ s ×ˢ s ×ˢ s).filter fun p => p.1 + p.2.1 = p.2.2.1 + p.2.2.2

theorem quadruples (s : Finset ℕ) (f : ℕ → ℕ) {b M : ℕ} (hb : 1 < b)
    (hl : ∀ i ∈ s, level b i (f i))
    (hs : ∀ i ∈ s, (s.filter fun j => f i = f j).card ≤ M) :
    (equalSums s).card ≤ 6 * (s.card*M*s.card) := by
  let D := pairs s f ×ˢ s
  have hd : ∀ {i j k}, i ∈ s → j ∈ s → k ∈ s → f i = f j → ((i,j),k) ∈ D :=
    fun hi hj hk he => mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,he⟩,hk⟩
  have hsize : D.card ≤ s.card*M*s.card := by
    unfold D
    rw [card_product]
    exact Nat.mul_le_mul_right _ (pairs_cap hs)
  refine le_trans (b := ((range 6).biUnion fun i => D.image (decode i)).card)
    (card_le_card ?_) (card_biUnion_le.trans ?_)
  · rintro ⟨x,y,z,w⟩ ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    simp only [mem_product] at ht
    obtain ⟨hx,hy,hz,hw⟩ := ht
    change x+y=z+w at he
    rcases repeated hb (hl x hx) (hl y hy) (hl z hz) (hl w hw) he with
      h'|h'|h'|h'|h'|h'
    · exact mem_biUnion.mpr ⟨0,by decide,mem_image.mpr ⟨((x,y),z),
        hd hx hy hz h', by simp [decode]; omega⟩⟩
    · exact mem_biUnion.mpr ⟨1,by decide,mem_image.mpr ⟨((x,z),y),
        hd hx hz hy h', by simp [decode]; omega⟩⟩
    · exact mem_biUnion.mpr ⟨2,by decide,mem_image.mpr ⟨((x,w),y),
        hd hx hw hy h', by simp [decode]; omega⟩⟩
    · exact mem_biUnion.mpr ⟨3,by decide,mem_image.mpr ⟨((y,z),x),
        hd hy hz hx h', by simp [decode]; omega⟩⟩
    · exact mem_biUnion.mpr ⟨4,by decide,mem_image.mpr ⟨((y,w),x),
        hd hy hw hx h', by simp [decode]; omega⟩⟩
    · exact mem_biUnion.mpr ⟨5,by decide,mem_image.mpr ⟨((z,w),x),
        hd hz hw hx h', by simp [decode]; omega⟩⟩
  · calc
      _ ≤ ∑ _i ∈ range 6, s.card*M*s.card :=
          sum_le_sum (fun _ _ => card_image_le.trans hsize)
      _ = _ := by simp

end Empirical
