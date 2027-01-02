import EMForward
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Choose

/-! # Bounding the forward dictionary and free branching -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

theorem forward_single (s : Finset ℕ) {D T N a q W : ℕ} {z : ℝ}
    (hD : 0 < D) (hT : 0 < T) (hN : N = D*T) (hsmall : D ≤ q) (hlarge : q ≤ W*D)
    (hparent : ∀ u ∈ s, u / T = a) :
    (s.filter fun u => forwardArc N D q u z).card ≤ (W+1)*2 := by
  let good := s.filter fun u => forwardArc N D q u z
  have h : ∀ u ∈ good, ∃ r m, lifted N D q u z r m :=
    fun _ hu => (mem_filter.mp hu).2
  choose! r m h using h
  let pts := Ico (0:ℤ) (↑(W+1:ℕ) : ℤ) ×ˢ range 2
  have hp : pts.card = (W+1)*2 := by simp [pts, Int.card_Ico]
  rw [← hp]
  change good.card ≤ pts.card
  apply card_le_card_of_injOn (fun u => (m u % (↑(W+1:ℕ) : ℤ), u % 2))
  · intro u _
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ (by positivity),
      Int.emod_lt_of_pos _ (by positivity)⟩, mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  · intro u hu v hv he
    exact child_unique hD hT hN hsmall hlarge (hparent _ (mem_filter.mp hu).1)
      (hparent _ (mem_filter.mp hv).1) (h u hu) (h v hv) (congrArg Prod.fst he)
      (congrArg Prod.snd he)

def high (b n k u : ℕ) := u / b^(n-k)

theorem high_stable {b n j k u : ℕ} (hj : j ≤ k) :
    high b n k u / b^(min n k - j) = high b n j u := by
  unfold high
  rw [Nat.div_div_eq_div_mul, ← pow_add, show n-k+(min n k-j)=n-j by omega]

theorem high_free (s : Finset ℕ) {b : ℕ} (hb : 0 < b) (n j k : ℕ) (hj : j ≤ k)
    (z : ℕ) (_hz : z ∈ s.image (high b n j)) :
    ((s.filter fun x => high b n j x = z).image (high b n k)).card ≤ b^(k-j) := by
  let T := b^(min n k-j)
  have hT : 0 < T := pow_pos hb _
  have ht : T ≤ b^(k-j) :=
    Nat.pow_le_pow_right hb (Nat.sub_le_sub_right (min_le_right n k) j)
  apply le_trans _ ht
  rw [← card_range T]
  apply card_le_card_of_injOn (fun y => y % T)
  · intro y _
    exact mem_range.mpr (Nat.mod_lt _ hT)
  · intro y hy y' hy' he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy'
    have hm : high b n k u / T = high b n k v / T := by
      unfold T
      rw [high_stable hj, high_stable hj, (mem_filter.mp hu).2, (mem_filter.mp hv).2]
    change high b n k u % T = high b n k v % T at he
    have h := Nat.mod_add_div (high b n k u) T
    rw [hm, he] at h
    exact h.symm.trans (Nat.mod_add_div _ _)

end Empirical
