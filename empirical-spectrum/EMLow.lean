import EMReverse

/-! # Reverse branching and the conditional grid -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

def low (b k u : ℕ) := u % b^k

theorem low_range {b j k u : ℕ} (hb : 0 < b) (hj : j ≤ k) :
    low b k u / b^j < b^(k-j) := by
  apply (Nat.div_lt_iff_lt_mul (show 0 < b^j by positivity)).mpr
  rw [← pow_add, Nat.sub_add_cancel hj]
  exact Nat.mod_lt _ (by positivity)

theorem low_stable {b j k u : ℕ} (hj : j ≤ k) :
    low b k u % b^j = low b j u :=
  Nat.mod_mod_of_dvd u (pow_dvd_pow b hj)

theorem low_free (s : Finset ℕ) {b : ℕ} (hb : 0 < b) (j k : ℕ) (hj : j ≤ k)
    (z : ℕ) (_hz : z ∈ s.image (low b j)) :
    ((s.filter fun x => low b j x = z).image (low b k)).card ≤ b^(k-j) := by
  rw [← card_range (b^(k-j))]
  apply card_le_card_of_injOn (fun y => y / b^j)
  · intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (low_range hb hj)
  · intro y hy y' hy' he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy'
    have hm := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    change low b k u / b^j = low b k v / b^j at he
    have h := Nat.mod_add_div (low b k u) (b^j)
    rw [low_stable hj, hm, he, ← low_stable (k := k) hj] at h
    exact h.symm.trans (Nat.mod_add_div _ _)

theorem low_single (s : Finset ℕ) {b j k q : ℕ} (hb : 0 < b) (hj : j ≤ k)
    (hq : Nat.Coprime q b) (z : ℕ) (r t : ℝ) :
    (((s.filter fun x => low b j x = z).image (low b k)).filter
      fun u => arc (b^k) (b^j) q u r t).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu,ha⟩ := mem_filter.mp hu
  obtain ⟨hv,hc⟩ := mem_filter.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  apply reverse_unique (pow_dvd_pow b hj) (hq.pow_right k)
    (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) _ ha hc
  change low b k x % b^j = low b k y % b^j
  rw [low_stable hj, low_stable hj, (mem_filter.mp hx).2, (mem_filter.mp hy).2]

end Empirical
