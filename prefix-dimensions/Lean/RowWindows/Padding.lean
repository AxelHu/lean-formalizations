module
public import RowWindows.Reset

/-!
# Infinite addresses defined using idle padding

A finite factor can in particular begin or end in the arbitrarily
long idle exterior. It still appears inside an actual finite tree.
-/

@[expose] public section
namespace RowWindows
open List

variable {α : Type*} {e : α} {A : List α → Prop} {D : ℕ → ℕ → Prop}

def Roomy (D : ℕ → ℕ → Prop) : Prop :=
  ∀ l r, ∃ B, ∀ g ≥ B, Spaced D l r g

def Padded (e : α) (A : List α → Prop) (D : ℕ → ℕ → Prop) (u : List α) : Prop :=
  ∃ w a b, Made e A D w ∧ u <:+: replicate a e ++ w ++ replicate b e

theorem Made.surround {w : List α} (hw : Made e A D w) (hD : Roomy D) (a b : ℕ) :
    ∃ z, Made e A D z ∧ replicate a e ++ w ++ replicate b e <:+: z := by
  obtain ⟨g,hg⟩ := hD w.length w.length
  have hx := hw.join hw (hg (g+a) (by omega))
  obtain ⟨s,hs⟩ := hD (w ++ replicate (g+a) e ++ w).length w.length
  have hy := hx.join hw (hs (b+s) (by omega))
  refine ⟨_,hy,w ++ replicate g e,replicate s e ++ w,?_⟩
  simp only [replicate_add, List.append_assoc]

theorem Padded.internal {u : List α} (hu : Padded e A D u) (hD : Roomy D) :
    ∃ z, Made e A D z ∧ u <:+: z := by
  obtain ⟨w,a,b,hw,h⟩ := hu
  obtain ⟨z,hz,hv⟩ := hw.surround hD a b
  exact ⟨z,hz,h.trans hv⟩

theorem Padded.quiet [DecidableEq α] {f : ℕ → α}
    (hf : ∀ n, Padded e A D (initial f n)) (hD : Roomy D)
    {r : ℕ} (hr : ¬ElementaryPrefix e A (initial f r)) (K N : ℕ) :
    ∃ n > N, K * cost e (initial f n) < n :=
  Realized.quiet (D := D) (fun i => (hf i).internal hD) hr K N

/-- Starting positions of two prescribed finite factors can be separated by
every sufficiently large integer. The symbols include all mask data. -/
theorem Padded.mixing {u v : List α} (hu : Padded e A D u) (hv : Padded e A D v)
    (hD : Roomy D) :
    ∃ B, ∀ n ≥ B, ∃ t, t.length = n ∧ Padded e A D (u ++ t ++ v) := by
  obtain ⟨x,hx,a,b,he⟩ := hu.internal hD
  obtain ⟨y,hy,c,d,hf⟩ := hv.internal hD
  subst x y
  obtain ⟨B,hB⟩ := hD (a ++ u ++ b).length (c ++ v ++ d).length
  refine ⟨B + b.length + c.length, ?_⟩
  intro n hn
  let g := n - b.length - c.length
  have hz := hx.join hy (hB g (by unfold g; omega))
  refine ⟨b ++ replicate g e ++ c,?_,_,0,0,hz,a,d,?_⟩
  · simp only [length_append,length_replicate]
    unfold g
    omega
  · simp

end RowWindows
