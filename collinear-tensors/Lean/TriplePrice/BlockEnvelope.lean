module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


/-- B indexes nonempty blocks of arbitrary positive lengths. d is the distance
of the normalized free degree from the prescribed mean. -/
def Approaches (d : B → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ b, d b < ε

def Bounded (f : B → ℝ) := ∃ l u, ∀ b, l ≤ f b ∧ f b ≤ u

def ball (d f : B → ℝ) (ε : ℝ) := f '' {b | d b < ε}
def tops (d f : B → ℝ) := (fun ε => sSup (ball d f ε)) '' Set.Ioi 0
def profile (d f : B → ℝ) : ℝ := sInf (tops d f)

/-- An upper bound at the prescribed mean, expressed without sequences. -/
def Above (d f : B → ℝ) (x : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ b, d b < δ → f b ≤ x + ε

theorem ball_nonempty (hd : Approaches d) (f : B → ℝ) {ε : ℝ} (he : 0 < ε) :
    (ball d f ε).Nonempty := by
  obtain ⟨b, hb⟩ := hd ε he
  exact ⟨f b, b, hb, rfl⟩

theorem ball_bounded (d : B → ℝ) (hf : Bounded f) (ε : ℝ) :
    BddAbove (ball d f ε) := by
  obtain ⟨l, u, h⟩ := hf
  exact ⟨u, by rintro _ ⟨b, _, rfl⟩; exact (h b).2⟩

theorem tops_nonempty (d f : B → ℝ) : (tops d f).Nonempty :=
  ⟨_, 1, zero_lt_one, rfl⟩

theorem tops_bounded (hd : Approaches d) (hf : Bounded f) : BddBelow (tops d f) := by
  have hbdd := ball_bounded d hf
  obtain ⟨l, _, h⟩ := hf
  refine ⟨l, ?_⟩
  rintro _ ⟨ε, he, rfl⟩
  obtain ⟨b, hb⟩ := hd ε he
  exact (h b).1.trans (le_csSup (hbdd ε) ⟨b, hb, rfl⟩)

theorem profile_upper (hf : Bounded f) (d : B → ℝ) : Above d f (profile d f) := by
  intro ε hε
  have hl := lt_add_of_pos_right (profile d f) hε
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (tops_nonempty d f) hl
  exact ⟨δ, hδ, fun b hb => (le_csSup (ball_bounded d hf δ) ⟨b, hb, rfl⟩).trans hu.le⟩

theorem Above.profile_le (h : Above d f x) (hd : Approaches d) (hf : Bounded f) :
    profile d f ≤ x := by
  by_contra! hx
  obtain ⟨δ, hδ, hu⟩ := h _ (half_pos (sub_pos.mpr hx))
  have hs : profile d f ≤ sSup (ball d f δ) :=
    csInf_le (tops_bounded hd hf) ⟨δ,hδ,rfl⟩
  have hb : sSup (ball d f δ) ≤ x + (profile d f - x) / 2 := by
    apply csSup_le (ball_nonempty hd f hδ)
    rintro _ ⟨b, h, rfl⟩
    exact hu b h
  linarith

theorem Above.mono (h : Above d f x) (hgf : ∀ b, g b ≤ f b) : Above d g x := by
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := h ε hε
  exact ⟨δ,hδ, fun b hb => (hgf b).trans (hu b hb)⟩

theorem Above.add (h : Above d f x) (h' : Above d g y) :
    Above d (fun b => f b + g b) (x+y) := by
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := h _ (half_pos hε)
  obtain ⟨η, hη, hv⟩ := h' _ (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη, fun b hb => ?_⟩
  obtain ⟨hu', hv'⟩ := lt_min_iff.mp hb
  linarith only [hu b hu', hv b hv']

theorem Above.const (d : B → ℝ) (x : ℝ) : Above d (fun _ => x) x :=
  fun _ h => ⟨1, zero_lt_one, fun _ _ => le_add_of_nonneg_right h.le⟩

theorem Above.scale (h : Above d f x) {a : ℝ} (ha : 0 ≤ a) :
    Above d (fun b => a * f b) (a*x) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using Above.const d 0
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := h _ (div_pos hε ha')
  refine ⟨δ, hδ, fun b hb => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (hu b hb) ha
  rwa [mul_add, mul_div_cancel₀ _ ha'.ne'] at hh

theorem Above.sum (S : Finset V) (F : V → B → ℝ) (c : V → ℝ)
    (h : ∀ v ∈ S, Above d (F v) (c v)) :
    Above d (fun b => ∑ v ∈ S, F v b) (∑ v ∈ S, c v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Above.const d 0
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Above.unscale (hd : Approaches d) (hf : Bounded f) {a : ℝ}
    (ha : 0 < a) (h : Above d (fun b => a * f b) x) :
    a * profile d f ≤ x := by
  have hg : Above d f (a⁻¹ * x) := by
    simpa only [inv_mul_cancel_left₀ ha.ne'] using h.scale (inv_pos.mpr ha).le
  exact (le_inv_mul_iff₀ ha).mp (hg.profile_le hd hf)

end TriplePrice.Mean
