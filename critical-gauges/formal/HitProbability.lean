import SurvivalRate
import BinaryLaw

/-! The recursion computes an actual event for the pushforward of
the infinite product. Equality at the threshold counts as a hit. -/
noncomputable section
namespace Critical.Cantor.Walk
open MeasureTheory Tree

variable {K : Set Point} {p H : ℝ} {u : Path}

def source (k : Attractor K) {p : ℝ} (h : Range p) :=
  bernoulli k ⟨p,h.1.le⟩ (show (⟨p,h.1.le⟩ : NNReal) ≤ 1 from h.lt.le)

instance source_prob (k : Attractor K) {p : ℝ} (h : Range p) :
    IsProbabilityMeasure (source k h) := bernoulli_prob k _ _

theorem source_mass (k : Attractor K) (h : Range p) (w : Path) :
    (source k h).real (cyl K w) = mass p w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [source,bernoulli,cylinder_product,mass_nil]
    simp
  | append_singleton u i ih =>
    unfold source bernoulli at *
    rw [next_mass,ih,mass_append,mass_one,mul_comm]
    cases i
    · rw [coin_left]; rfl
    · rw [coin_right]; rfl

def hitSet (K : Set Point) (p H : ℝ) (n : ℕ) (u : Path) : Set Point :=
  {x | ∃ v : Path, v.length ≤ n ∧ H ≤ excess p (u++v) ∧ x ∈ cyl K (u++v)}

theorem hit_sub (k : Attractor K) (p H : ℝ) (n : ℕ) (u : Path) :
    hitSet K p H n u ⊆ cyl K u := by
  rintro _ ⟨v,_,_,x,hx,rfl⟩
  rw [Quad.append,Function.comp_apply]
  exact ⟨_,k.in_word v hx,rfl⟩

theorem hit_now (k : Attractor K) (n : ℕ) (stop : H ≤ excess p u) :
    hitSet K p H n u = cyl K u := by
  apply Set.Subset.antisymm (hit_sub k _ _ _ _)
  intro x hx
  exact ⟨[],by simp,by simpa using stop,by simpa using hx⟩

theorem hit_none (stay : excess p u < H) : hitSet K p H 0 u = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨v,e,hit,_⟩
  have eq : v = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)
  rw [eq,List.append_nil] at hit
  exact (not_le.mpr stay) hit

theorem hit_next (stay : excess p u < H) (n : ℕ) :
    hitSet K p H (n+1) u = hitSet K p H n (u++[false]) ∪ hitSet K p H n (u++[true]) := by
  ext x
  constructor
  · rintro ⟨v,e,hit,hx⟩
    cases v with
    | nil =>
      rw [List.append_nil] at hit
      exact False.elim ((not_le.mpr stay) hit)
    | cons i v =>
      have a : x ∈ hitSet K p H n (u++[i]) :=
        ⟨v,by simpa using e,by simpa using hit,by simpa using hx⟩
      cases i
      · exact Or.inl a
      · exact Or.inr a
  · have h (i : Bool) : x ∈ hitSet K p H n (u++[i]) → x ∈ hitSet K p H (n+1) u := by
      rintro ⟨v,e,hit,hx⟩
      exact ⟨i::v,by simpa using e,by simpa using hit,by simpa using hx⟩
    exact fun hx => Or.elim hx (h false) (h true)

theorem hit_compact (k : Attractor K) (p H : ℝ) (n : ℕ) (u : Path) :
    IsCompact (hitSet K p H n u) := by
  induction n generalizing u with
  | zero =>
    rcases lt_or_ge (excess p u) H with stay|stop
    · rw [hit_none stay]
      exact isCompact_empty
    · rw [hit_now k 0 stop]
      exact k.compact.image (word_cont u)
  | succ n ih =>
    rcases lt_or_ge (excess p u) H with stay|stop
    · rw [hit_next stay]
      exact (ih _).union (ih _)
    · rw [hit_now k _ stop]
      exact k.compact.image (word_cont u)

theorem hit_mass (k : Attractor K) (h : Range p) (H : ℝ) (n : ℕ) (u : Path) :
    (source k h).real (hitSet K p H n u) = mass p u * (1-live p H n u) := by
  induction n generalizing u with
  | zero =>
    rcases lt_or_ge (excess p u) H with stay|stop
    · simp [hit_none stay,live,stay]
    · rw [hit_now k _ stop,live_dead stop,source_mass,sub_zero,mul_one]
  | succ n ih =>
    rcases lt_or_ge (excess p u) H with stay|stop
    · have d := (Tree.disjoint k u).mono (hit_sub k p H n _) (hit_sub k p H n _)
      rw [hit_next stay,measureReal_union d (hit_compact k _ _ _ _).measurableSet,
        ih,ih,mass_append,mass_append,mass_one,mass_one,live_split stay]
      simp only [weight,Bool.false_eq_true,↓reduceIte]
      ring
    · rw [hit_now k _ stop,live_dead stop,source_mass,sub_zero,mul_one]

def reached (K : Set Point) (p H : ℝ) (n : ℕ) := hitSet K p H n []

theorem reached_iff {x : Point} {n : ℕ} :
    x ∈ reached K p H n ↔ ∃ w : Path, w.length ≤ n ∧ H ≤ excess p w ∧ x ∈ cyl K w := by
  simp only [reached,hitSet,Set.mem_setOf_eq,List.nil_append]

theorem unhit (k : Attractor K) (h : Range p) (H : ℝ) (n : ℕ) :
    (source k h).real (reached K p H n)ᶜ = live p H n [] := by
  have a := measureReal_add_measureReal_compl (μ := source k h) (hit_compact k p H n []).measurableSet
  rw [probReal_univ,hit_mass,mass_nil] at a
  unfold reached
  linarith only [a]

end Critical.Cantor.Walk
