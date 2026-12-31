import LocalTiles.Variation
import LocalTiles.Lists

/-! # Fractions in a fixed physical chart -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Fibre

variable {Ω E J : Type*}
    {d k : ℕ} {X F : Ω → Frame d} {B : Set Ω} {v : Ω → E}
    {P : E → Frame d} {a : E → Block d}
    {l : Ω → J} {g : E → J → Frame d}
    {s t u w : Block d} {C H A δ : ℝ}
    {z : Ω → Fin k → ℝ} {r : Fin k → ℝ}

def address (l : Ω → J) (F : Ω → Frame d) (t : Block d) :=
  pair l (fun x ↦ mesh t (F x))

def coord (F : Ω → Frame d) (t : Block d) (x : Ω) := picture (part t (F x))

def OnCell (B : Set Ω) (v : Ω → E) (l : Ω → J) (F : Ω → Frame d)
    (t : Block d) (z : Ω → Fin k → ℝ) (L : Fin k → ℝ) :=
  ∀ x ∈ B, ∀ y ∈ B, v x = v y → address l F t x = address l F t y →
    ∀ i, |z x i - z y i| ≤ L i * dist (coord F t x) (coord F t y)

variable {L : Fin k → ℝ}

lemma on_fibre (h : ∀ x ∈ B, Carries (P (v x)) (a (v x)) (g (v x) (l x)) (X x) (F x) C)
    (hg : ∀ x ∈ B, Gap u (stack (a (v x)) t) δ)
    (hs : Shrinks t) (hc : 0 ≤ C) (hd : 0 ≤ δ)
    {x y : Ω} (hx : x ∈ B) (hy : y ∈ B) (he : v x = v y)
    (hm : report X u x = report X u y) (ha : address l F t x = address l F t y) :
    dist (coord F t x) (coord F t y) ≤ oscillation d C δ := by
  obtain ⟨hl,ht⟩ := Prod.mk.inj ha
  have hy' := h y hy
  rw [← he,← hl] at hy'
  exact variation (h x hx) hy' hm ht (hg x hx) hs hc hd

lemma on_cell (h : ∀ x ∈ B, Carries (P (v x)) (a (v x)) (g (v x) (l x)) (X x) (F x) C)
    (hg : ∀ x ∈ B, Gap u (stack (a (v x)) t) δ)
    (hs : Shrinks t) (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (hz : OnCell B v l F t z L) (hL : ∀ i, 0 ≤ L i)
    (hr : ∀ i, 0 < r i) (he : ∀ i, L i * oscillation d C δ < r i) :
    MeshCounts.On B v (pair (report X u) (address l F t)) (fun x ↦ bins r (z x))
      (allowance k) := by
  apply bins_count hr
  intro x hx y hy hv hp i
  obtain ⟨hm,ha⟩ := Prod.mk.inj hp
  have hh := on_fibre h hg hs hc hd hx hy hv hm ha
  exact (hz _ hx _ hy hv ha i).trans_lt
    ((mul_le_mul_of_nonneg_left hh (hL i)).trans_lt (he i))

end Fibre

section Count

variable {Ω E J : Type*}
    {d k : ℕ} {X F : Ω → Frame d} {B : Set Ω} {v : Ω → E}
    {P : E → Frame d} {a : E → Block d}
    {l : Ω → J} {g : E → J → Frame d}
    {s t u w : Block d} {C H A δ : ℝ}
    {z : Ω → Fin k → ℝ} {r : Fin k → ℝ}

variable [Fintype J] [Nonempty J] {L : Fin k → ℝ} {q : Block d}

def bill (d n k : ℕ) (C H A : ℝ) :=
  FlagTiles.price d (1+A*FlagTiles.diameter d) +
    (localCost d n C H + allowance k)

def bundle (X F : Ω → Frame d) (l : Ω → J) (q t : Block d) (z : Ω → Fin k → ℝ)
    (r : Fin k → ℝ) :=
  pair (report X q) (pair (address l F t) (fun x ↦ bins r (z x)))

/-- The conditioning history needs to identify the prefix action.
It need not identify the later word, or even the local chart index. -/
theorem count (h : ∀ x ∈ B, Carries (P (v x)) (a (v x)) (g (v x) (l x)) (X x) (F x) C)
    (ha : ∀ x ∈ B, Round (a (v x)) w H) (ht : Shrinks (relative_width s w))
    (hc : 0 ≤ C) (hh : 0 ≤ H)
    (h₁ : Gap u s δ) (hd : 0 ≤ δ) (h₂ : Gap u q A) (hA : 0 ≤ A)
    (hz : OnCell B v l F (relative_width s w) z L)
    (hL : ∀ i, 0 ≤ L i) (hr : ∀ i, 0 < r i)
    (he : ∀ i, L i * oscillation d C (δ*H) < r i) :
    MeshCounts.On B v (pair (report X s) (report X u))
      (bundle X F l q (relative_width s w) z r)
      (bill d (Fintype.card J) k C H A) := by
  have hl : MeshCounts.On B v (report X s) (address l F (relative_width s w))
      (localCost d (Fintype.card J) C H) :=
    (FlagTiles.conversion h (fun x hx ↦ (align_rounding s (ha x hx)).1)
      (fun x hx ↦ (align_rounding s (ha x hx)).2) ht hc hh).1
  have hx := on_cell h
    (fun x hx ↦ FlagWindows.chain h₁ (align_rounding s (ha x hx)).2 hd)
    ht hc (mul_nonneg hd hh) hz hL hr he
  have hq : MeshCounts.On B v (report X u) (report X q)
      (FlagTiles.price d (1+A*FlagTiles.diameter d)) :=
    conditional_mesh _ (fun x hx ↦ (h x hx).initial) h₂ hA
  apply together
  · exact side hq Prod.snd (fun _ _ ↦ rfl)
  apply append
  · exact side hl Prod.fst (fun _ _ ↦ rfl)
  exact side hx (fun p ↦ (p.1.2,p.2)) (fun _ _ ↦ rfl)

end Count

end LocalTiles
end
