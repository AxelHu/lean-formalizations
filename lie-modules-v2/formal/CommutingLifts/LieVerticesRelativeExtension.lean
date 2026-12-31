module
public import CommutingLifts.LieVerticesRelativePanels

/-!
# Extending rows indexed by the points off a hyperplane
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f : List P → A}
    {F : List P → P → List P → A}

variable {g : P → List P → A}

def Rows (E H Y : P) (g : P → List P → A) :=
  ∀ ⦃l s⦄, g l s ≠ 0 → Point E H l ∧ Chamber H Y s

def front (F : List P → P → List P → A) (l : P) (b : List P) := F [] l b

def across (E H : P) (g : P → List P → A) (a : List P) (x : P) (b : List P) :=
  if Rise E H (finish ⊥ a) x then
    (-1 : ℤ)^a.length • ∑ l : P, if l ≤ x then g l (a ++ b) else 0
  else 0

omit [Fintype P] in
theorem Cut.front_rows (h : Cut E H) (hs : Sound E H Y F) : Rows E H Y (front F) := by
  intro l b hn
  have hc := hs hn
  exact ⟨⟨hc.rise.1,by rw [h.rise_dim hc.rise,finish_nil,Geometry.zero]⟩,hc.small⟩

theorem across_sound (hg : Rows E H Y g) : Sound E H Y (across E H g) := by
  intro a x b hn
  rw [across] at hn
  split at hn
  next hr =>
    refine ⟨hr,?_⟩
    by_contra hc
    have hz (l : P) : g l (a ++ b) = 0 :=
      Classical.byContradiction fun he => hc (hg he).2
    simp [hz] at hn
  next => contradiction

theorem Cut.front_across (h : Cut E H) (hg : Rows E H Y g) :
    front (across E H g) = g := by
  funext l b
  simp only [front,across,finish_nil,List.length_nil,List.nil_append,pow_zero,one_smul]
  split
  next hr =>
    rw [sum_eq_single l]
    · exact ite_eq_left le_rfl
    · intro u _ hne
      split
      next hu =>
        by_contra hn
        have hf := (hg hn).1.2
        exact hne (dim_eq hu (by rw [h.rise_dim hr, Geometry.zero,hf]))
      next => rfl
    · simp
  next hr =>
    by_contra hn
    exact hr (hg (Ne.symm hn)).1.rise

theorem Cut.across_sum (h : Cut E H) (hg : Rows E H Y g) (a b : List P)
    (hx : finish ⊥ a ≤ x) (ha : finish ⊥ a ≤ H) :
    (∑ z : P, if z ≤ x then across E H g a z b else 0) =
      (-1 : ℤ)^a.length • (∑ l : P, if l ≤ x then g l (a ++ b) else 0) := by
  let q := finish ⊥ a
  have comb (z : P) :
      (if z ≤ x then across E H g a z b else 0) =
        (-1 : ℤ)^a.length • ∑ l : P, if l ≤ x ∧ l ⊔ q = z then g l (a ++ b) else 0 := by
    have aux (l : P) :
        (if z ≤ x then if Rise E H q z then if l ≤ z then g l (a ++ b) else 0
            else 0 else 0) = (if l ≤ x ∧ l ⊔ q = z then g l (a ++ b) else 0) := by
      by_cases hn : g l (a ++ b) = 0
      · simp [hn]
      have hl := (hg hn).1
      have he : (z ≤ x ∧ Rise E H q z ∧ l ≤ z) ↔ (l ≤ x ∧ l ⊔ q = z) := by
        constructor
        · rintro ⟨hz,hr,hz'⟩
          exact ⟨hz'.trans hz,by rw [← hr.2,h.recover hl.1 hz' hr.1.1]⟩
        · rintro ⟨hlx,rfl⟩
          exact ⟨sup_le hlx hx,h.lift hl.1 (hl.rise.2.le.trans bot_le) ha,le_sup_left⟩
      simp only [← ite_and,he]
    simp_rw [← aux]
    unfold across
    change (if z ≤ x then if Rise E H q z then _ else _ else _) = _
    by_cases hz : z ≤ x <;> by_cases hr : Rise E H q z <;> simp [hz,hr]
  simp_rw [comb]
  rw [← smul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro l _
  by_cases hl : l ≤ x
  · simp [hl]
  · simp [hl]

end
end CommutingLifts.LieVertices.Relative
