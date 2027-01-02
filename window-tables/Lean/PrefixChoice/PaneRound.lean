module
public import PrefixChoice.PaneEvents

/-!
# A fully scheduled doubling round and the last pair test
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


/-- A round with m parents and n added columns. Only prefixes which
separate both children of some parent require new tests. -/
structure Round (H : α → X → Prop) (K m n : ℕ) where
  add : Token → ℕ → α
  pos : ℕ → ℕ
  bound : ∀ s < m, pos s < n
  split : ∀ s < m, add (s,false) (pos s) ≠ add (s,true) (pos s)
  early : ∀ s < m, ∀ j < pos s, add (s,false) j = add (s,true) j
  cap : ∀ (D : Finset Token), inside D m → ∀ s, Latest D s →
    (∀ j ≤ pos s, Visible H (D.image fun x => add x j)) → #D ≤ K

namespace Grid
variable (G : Grid) {c : ℕ}

noncomputable def round (ht : Closed H t r d h) (hr : 1 ≤ r)
    (hd : 2 ≤ d) (hu : m ≤ G.size (h+1)) (f : G.Words α w)
    (hf : ∀ i, Separates H r (c * w (i+1)) (f i)) :
    Round H (r+d-1) m #(G.agenda w c m h) := by
  let o := timetable (G.agenda w c m h) G.time
  let y := o.write (G.column t f h) (t.last (0,false))
  let p (s : ℕ) := o.pos (0,s,0)
  have he (s : ℕ) (hs : s < m) : y (p s) = G.splitCol t h s :=
    o.at_col _ _ (G.split_mem hs)
  refine ⟨fun x j => y j x,p,fun s hs => o.bound _ (G.split_mem hs),?_,?_,?_⟩
  · intro s hs
    rw [he s hs]
    simp only [splitCol,Function.comp_apply,view_now]
    exact ht.1
  · intro s hs j hj
    exact o.at_earlier _ _ (G.split_mem hs) (fun z _ => G.column_early t f h s z)
      (G.only_split (s := s)) hj
  intro D hD s hs hv
  have hm : s < m := hD _ hs.1.1
  apply G.local_cap ht hr hd hu hD hs f c hf
  · intro i hi hm' l hl
    let z : Event := (i+1,s/G.size i,l)
    have hz : z ∈ G.agenda w c m h := G.earlier_gate hm hi hm' hl
    have hlt : G.time z < G.time (0,s,0) := by
      change 2 * G.start i s < 2*s+1
      have := G.start_le i s
      omega
    have hw := hv (o.pos z) (o.advance _ hz _ (G.split_mem hm) hlt).le
    have hcol : y (o.pos z) = G.guardCol t f h i (G.start i s) l := o.at_col _ _ hz
    change Visible H (D.image (y (o.pos z))) at hw
    rwa [hcol] at hw
  have hw := hv (p s) le_rfl
  change Visible H (D.image (y (p s))) at hw
  rwa [he s hm] at hw

end Grid

end PrefixChoice.Window.Game
