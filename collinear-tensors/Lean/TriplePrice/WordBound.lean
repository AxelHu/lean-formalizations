module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A finite word bound for the invariant-lattice argument

With alphabet size a, power n, and q requested blocks, take k=nq.
In a block of length k+q, either two of the first q length-k windows
coincide, giving a power, or they are pairwise distinct. In the latter
case q identical disjoint blocks supply all q windows in any desired
order. No compactness or infinite recurrence lemma is used.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Word

open Finset
open scoped Classical
variable {A B : Type*} {n q k N : ℕ}

/-- Only positions below N will be used. -/
def window (x : ℕ → A) (a k : ℕ) : Fin k → A := fun i => x (a + i.val)

/-- The displayed segment of length n*d has a positive period d. -/
def Power (x : ℕ → A) (n N : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a + n*d ≤ N ∧
    ∀ j, j+d < n*d → x (a+j+d) = x (a+j)

/-- The blocks start at the pos values and each includes its entire
prefix. The portion between two prescribed prefixes joins the earlier
block. The order key can, in particular, be lexicographic. -/
def Descent [LinearOrder B] (x : ℕ → A) (q k N : ℕ) (key : (Fin k → A) → B) : Prop :=
  ∃ pos : Fin q → ℕ, (∀ i, pos i + k ≤ N) ∧ ∀ i j, i < j →
    pos i + k ≤ pos j ∧ key (window x (pos j) k) < key (window x (pos i) k)

theorem frequent [Fintype A] (f : Fin N → A) (h : Fintype.card A * q < N) :
    ∃ b : A, ∃ g : Fin q ↪o Fin N, ∀ i, f (g i) = b := by
  have ex : ∃ b, q ≤ #(univ.filter (fun i => f i = b)) := by
    by_contra! he
    have hle : ∑ b, #(univ.filter (fun i => f i = b)) ≤ ∑ _ : A, q :=
      sum_le_sum (fun b _ => (he b).le)
    have hsum : ∑ b, #(univ.filter (fun i => f i = b)) = N := by
      simpa using (sum_fiberwise univ f (fun _ => (1 : ℕ)))
    rw [hsum, sum_const_nat (fun _ _ => rfl), card_univ] at hle
    exact h.not_ge hle
  obtain ⟨b,hb⟩ := ex
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq hb
  exact ⟨b, t.orderEmbOfFin he, fun i => (mem_filter.mp (ht (orderEmbOfFin_mem t he i))).2⟩

theorem window_inj {x : ℕ → A} (hn : ¬ Power x n N) (a : ℕ)
    (ha : a + (n*q+q) ≤ N) :
    Function.Injective (fun i : Fin q => window x (a+i.val) (n*q)) := by
  have strict (i j : Fin q) (h : i < j)
      (he : window x (a+i.val) (n*q) = window x (a+j.val) (n*q)) : False := by
    let d := j.val - i.val
    have hd : 0 < d := Nat.sub_pos_of_lt h
    have hd' : d ≤ q := (Nat.sub_le _ _).trans j.isLt.le
    have hu := Nat.mul_le_mul_left n hd'
    have hj : a+i.val+d = a+j.val := by unfold d; omega
    refine hn ⟨a+i.val, d, hd, by omega, ?_⟩
    intro l hl
    have eq := congrFun he ⟨l, by omega⟩
    change x (a+i.val+l) = x (a+j.val+l) at eq
    rw [show a+i.val+l+d = a+j.val+l by omega, eq]
  intro i j h
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact (strict i j hlt h).elim
  · exact heq
  · exact (strict j i hgt h.symm).elim

theorem descending [LinearOrder B] (f : Fin q → B) (hf : Function.Injective f) :
    ∃ g : Fin q → Fin q, ∀ i j, i < j → f (g j) < f (g i) := by
  let s := univ.image f
  have hs : #s = q := by simp [s, card_image_of_injective _ hf]
  let e := s.orderEmbOfFin hs
  have h : ∀ i : Fin q, ∃ j : Fin q, f j = e i.rev := by
    intro i
    have hm := mem_image.mp (orderEmbOfFin_mem s hs i.rev)
    obtain ⟨j,_,he⟩ := hm
    exact ⟨j,he⟩
  choose g hg using h
  refine ⟨g, fun i j hij => ?_⟩
  rw [hg i, hg j]
  exact e.strictMono (Fin.rev_lt_rev.mpr hij)

def bound (a n q : ℕ) := (a^(n*q+q)*q + 1) * (n*q+q)

theorem finite_words [Fintype A] [LinearOrder B] (x : ℕ → A) (hq : 0 < q)
    (key : (Fin (n*q) → A) → B) (hk : Function.Injective key)
    (hN : bound (Fintype.card A) n q ≤ N) :
    Power x n N ∨ Descent x q (n*q) N key := by
  by_cases hp : Power x n N
  · exact Or.inl hp
  right
  let w := n*q+q
  let m := Fintype.card A ^ w * q + 1
  have hmw : m*w ≤ N := hN
  let blocks := fun j : Fin m => window x (j.val*w) w
  have hcard : Fintype.card (Fin w → A)*q < m := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨b,g,hg⟩ := frequent blocks hcard
  have within (i : Fin q) : (g i).val*w + w ≤ N := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right w (g i).isLt).trans hmw
  let start := fun i j : Fin q => (g i).val*w + j.val
  let first : Fin q := ⟨0,hq⟩
  let f := fun j => key (window x (start first j) (n*q))
  have hf : Function.Injective f := hk.comp (window_inj hp _ (within first))
  obtain ⟨p,hs⟩ := descending f hf
  have same (i j : Fin q) :
      key (window x (start i j) (n*q)) = f j := by
    have hEq := (hg i).trans (hg first).symm
    apply congrArg key
    ext l
    have hh : j.val + l.val < w := by unfold w; omega
    have h := congrFun hEq ⟨j.val+l.val,hh⟩
    simpa only [start, blocks, window, Nat.add_assoc] using h
  refine ⟨fun i => start i (p i), ?_, ?_⟩
  · intro i
    have h := within i
    have hl := (p i).isLt
    change (g i).val*w + (p i).val + n*q ≤ N
    omega
  intro i j hij
  constructor
  · have hgij : (g i).val + 1 ≤ (g j).val := g.strictMono hij
    have h := Nat.mul_le_mul_right w hgij
    rw [Nat.succ_mul] at h
    have hl := (p i).isLt
    change (g i).val*w + (p i).val + n*q ≤ (g j).val*w + (p j).val
    omega
  · rw [same, same]
    exact hs i j hij

end TriplePrice.Word
