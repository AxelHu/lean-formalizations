import Conditioning
import TruncatedTests
import Locality

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

def reverseAt (v i : ℕ) := if i < v then v-1-i else i

theorem reverse_twice (v i : ℕ) : reverseAt v (reverseAt v i) = i := by
  unfold reverseAt
  split_ifs <;> omega

variable {C Y : Type*} {d v l n : ℕ} {c : C}
def symbols (d v : ℕ) (c : C) :=
  observe (fun i => site d (reverseAt v i)) c

theorem symbol_at (x : Stream C d) (i : Fin d) :
    symbols d v c x (reverseAt v i.val) = x i := by
  simp [symbols, observe, site, reverse_twice, i.isLt]

theorem symbols_independent [Fintype C] (row : Fin d → Law C) (v : ℕ) (c : C) :
    Independent (productLaw row) (symbols d v c) := by
  apply product_independent
  intro a b i ha hb
  have h : reverseAt v a = reverseAt v b := by
    unfold site at ha hb
    split at ha <;> split at hb <;> simp_all only [Option.some.injEq, reduceCtorEq]
    exact congrArg Fin.val (ha.trans hb.symm)
  simpa only [reverse_twice] using congrArg (reverseAt v) h

def inside (l v : ℕ) (f : Stream C d → Y) :=
  ∀ x y, (∀ i : Fin d, l ≤ i.val → i.val < v → x i = y i) → f x = f y

theorem inside_past {f : Stream C d → Y} (h : inside l v f) {k : ℕ} (hvk : v ≤ k) :
    past k f := by
  intro x y
  apply h
  intro i _ hi
  exact if_neg (by omega : ¬ k ≤ i.val)

theorem inside_future {f : Stream C d → Y} (h : inside l v f) {k : ℕ} (hkl : k ≤ l) :
    future k f := by
  intro x y
  apply h
  intro i hi _
  exact if_pos (by omega : k ≤ i.val)

theorem inside_of_reads {f : Stream C d → Y} (h : Reads (symbols d (l+n) c) (range n) f) :
    inside l (l+n) f := by
  intro x y hxy
  apply h
  intro i hi
  rw [mem_range] at hi
  unfold symbols observe site
  have he : reverseAt (l+n) i = l+n-1-i := if_pos (by omega)
  simp only [he]
  by_cases hj : l+n-1-i < d
  · simp only [dif_pos hj]
    exact hxy ⟨_,hj⟩ (by dsimp; omega) (by dsimp; omega)
  simp only [dif_neg hj]

theorem read_by_sites {f : Stream C d → Y} (h : inside l v f) (c : C) (n : ℕ) :
    Reads (symbols d n c) ((Ico l v).image (reverseAt n)) f := by
  intro x y eq
  apply h
  intro i hi hv
  have e := eq (reverseAt n i.val) (mem_image.mpr ⟨i.val,mem_Ico.mpr ⟨hi,hv⟩,rfl⟩)
  rw [symbol_at, symbol_at] at e
  exact e

variable {R : Type*} [Fintype C] [NormedField R] {N : ℕ}
  {row : Fin d → Law C} {w : Stream C d → ℕ → ℕ → R} {L : Rates}

/-- Windows in every contiguous subword use the same input weights. -/
def WindowLaw (row : Fin d → Law C) (L : Rates) (w : Stream C d → ℕ → ℕ → R)
    (c : C) (N : ℕ) :=
  ∀ l n, l+n ≤ N → Rule L (productLaw row) (symbols d (l+n) c) w l n

theorem product_inside (hw : WindowLaw row L w c N) (h : l+n ≤ N) :
    inside l (l+n) (fun x => product (w x) l n) :=
  inside_of_reads (block_product (hw l n h) (show n ≤ N by omega))

theorem piece_inside (hw : WindowLaw row L w c N) (h : l+(n+1) ≤ N) :
    inside l (l+(n+1)) (fun x => piece (w x) N l n) :=
  inside_of_reads (block_piece (hw l (n+1) h) N)

end Scan

end FlagRecovery.Pressure
