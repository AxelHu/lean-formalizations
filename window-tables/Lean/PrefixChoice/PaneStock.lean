module
public import PrefixChoice.PaneRead

/-!
# One finite stock of rows gives a table for every backward window
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

/-- Index zero is reserved for the current pair. At the star h+1 the
stock consists of single rows. -/
def Available (m h : ℕ) (x : Row) :=
  x.1.1 ≤ h+1 ∧ x.1.2 < m ∧ (x.1.1 = 0 → x.1.2 = 0) ∧
  (x.1.1 = h+1 → x.2 = false)

def sample (u : Token) : Row := ((u.1,0),u.2)

def chart (w : ℕ → ℕ) (n : ℕ) (f : ℕ → Y → α) (R : Row → Y) : Chart α w where
  last u := f n (R (sample u))
  ink _i u k := f (n-k.val) (R (sample u))

structure Stock (S : Finset Y) (f : ℕ → Y → α) (w : ℕ → ℕ)
    (n m h : ℕ) (R : Row → Y) : Prop where
  mem : ∀ x, Available m h x → R x ∈ S
  inj : Set.InjOn R {x | Available m h x}
  fresh : f n (R (sample (0,false))) ≠ f n (R (sample (0,true)))
  early : ∀ x, Available m h x → x.1.1 ≤ h → ∀ k, k+w x.1.1 ≤ n →
    f k (R x) = f k (R (x.1,false))
  late : ∀ x, Available m h x → 0 < x.1.1 → ∀ k, k < w (x.1.1-1) →
    f (n-k) (R x) = f (n-k) (R (sample (mark x)))

theorem Challenge.available (hc : Challenge H t r d h e J) (hd : 2 ≤ d)
    (h1 : d ≤ m) (h2 : p ≤ m) {x : Row} (hx : x ∈ chosen p e J) : Available m h x := by
  rcases mem_union.mp hx with ha|hb
  · obtain ⟨he,hx⟩ := mem_singles.mp ha
    have hz : x.1.1 = e.1 := congrArg Prod.fst he
    have hz' : x.2 = e.2 := congrArg Prod.snd he
    have := hc.seed_pos hd
    have := hc.levels
    exact ⟨by omega,by omega,by omega,fun q => hz'.trans (hc.star (hz.symm.trans q))⟩
  have hl := hc.slot_below hd (mem_both.mp hb)
  have := hc.levels
  rcases mem_insert.mp (mem_both.mp hb) with he|he
  · have hi : x.1.2 = 0 := congrArg Prod.snd he
    exact ⟨by omega,by omega,fun _ => hi,fun h' => False.elim (by omega)⟩
  obtain ⟨hpos,_,hid⟩ := hc.slots _ he
  exact ⟨by omega,by omega,fun h' => False.elim (by omega),fun h' => False.elim (by omega)⟩

variable {S : Finset Y} {f : ℕ → Y → α} {R : Row → Y}

theorem Stock.earlier_read (hs : Stock S f w n m h R) (hm : Mesh H (d+p))
    (hw : w 0 = 1) (hinc : Monotone w)
    (hc : Challenge H (chart w n f R) (d+p) d h e J)
    (hd : 2 ≤ d) (h1 : d ≤ m) (h2 : p ≤ m) {k : ℕ} (hk : k < n) :
    Visible H ((chosen p e J).image (f k ∘ R)) := by
  have hleft (x : Row) (hx : x ∈ both (insert top J)) (hw' : w x.1.1 ≤ n-k) :
      (f k ∘ R) x = (f k ∘ R) (x.1,false) := by
    have hl := hc.slot_below hd (mem_both.mp hx)
    have := hc.levels
    exact hs.early x (hc.available hd h1 h2 (mem_union_right _ hx)) (by omega) k (by omega)
  apply hm
  by_cases he : ∃ i, i < e.1 ∧ n-k < w i
  · let i := Nat.find he
    obtain ⟨hu,hv⟩ := Nat.find_spec he
    change i < e.1 at hu
    change n-k < w i at hv
    have hi : 0 < i := Nat.pos_of_ne_zero fun h' => by rw [h',hw] at hv; omega
    refine hc.read_column (v := ⟨n-k,hv⟩) hi hu ?_ ?_
    · intro x hx ho
      have heq := hs.late x (hc.available hd h1 h2 hx) (by omega) (n-k)
        (hv.trans_le (hinc (by omega)))
      simpa only [Function.comp_apply,chart,Nat.sub_sub_self hk.le] using heq
    intro x hx hi'
    apply hleft x hx
    exact le_of_not_gt fun ha => Nat.find_min he hi' ⟨hi'.trans hu,ha⟩
  apply hc.early
  intro x hx
  exact hleft x hx (le_of_not_gt fun ha =>
    he ⟨_,hc.slot_below hd (mem_both.mp hx),ha⟩)

theorem Stock.closed (hs : Stock S f w n m h R) (hm : Mesh H (d+p))
    (hw : w 0 = 1) (hinc : Monotone w) (hd : 2 ≤ d) (h1 : d ≤ m) (h2 : p ≤ m)
    (hcap : Screen H S f (d+p+d-1) n) :
    Closed H (chart w n f R) (d+p) d h := by
  refine ⟨hs.fresh,?_⟩
  intro e J hc
  have hsub : (chosen p e J).image R ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hs.mem x (hc.available hd h1 h2 hx)
  have hsize : #((chosen p e J).image R) = p + 2*d := by
    rw [card_image_iff.mpr, hc.size hd p]
    exact hs.inj.mono fun _ hx => hc.available hd h1 h2 hx
  suffices #((chosen p e J).image R) ≤ d+p+d-1 by omega
  apply hcap _ hsub
  intro k hk
  rw [image_image]
  rcases lt_or_eq_of_le hk with hlt|rfl
  · exact hs.earlier_read hm hw hinc hc hd h1 h2 hlt
  apply hc.final_visible
  intro x hx
  have ha := hc.available hd h1 h2 hx
  by_cases hl : x.1.1 = 0
  · have hz : x = sample (mark x) := by
      have := ha.2.2.1 hl
      simp [sample,mark,← this]
    change f _ (R x) = f _ (R (sample (mark x)))
    exact congrArg (f _ ∘ R) hz
  have hw0 : 1 ≤ w (x.1.1-1) := hw ▸ hinc (Nat.zero_le _)
  exact hs.late x ha (by omega) 0 hw0

end PrefixChoice.Window.Game
