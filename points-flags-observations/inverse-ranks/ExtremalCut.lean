import SelectedEntries
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import SingleCut

/-! ### SharpTwoPairs -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! A sharp obstruction from two readings of successive coordinates.
The hypotheses record four simple columns, without requiring that
the first and second maps have any common independent position. -/

open Finset
open scoped Matrix.Norms.Operator
variable {d : ℕ} {s : Spectrum d} {E : Finset (Col d)}
variable {x y z w : Col d} {a b δ : ℝ}

structure SoloExample (s : Spectrum d) (E : Finset (Col d)) (δ : ℝ) : Prop where
  permitted : Accessible E
  margin : Separates (s.cost.quote 1 1) E δ
  optimal : Limit s.cost E δ
  witnesses : ∃ k l, ∃ F : Mat d →ₗ[ℝ] (Fin k → ℝ), ∃ G : Mat d →ₗ[ℝ] (Fin l → ℝ),
    k = 2 ∧ l = 2 ∧
    (∀ Y, AnalyticAt ℝ F Y ∧ AnalyticAt ℝ G Y) ∧
    genericRank F E = 2 ∧ genericRank G E = 1 ∧
    ∀ budget, compatible F G s budget (δ / (2 - δ) / 2)

theorem two_pairs (hd : 0 < δ) (hu : δ < 1)
    (hE : Separates (s.cost.quote 1 1) E δ)
    (hx : Nearest x) (hy : Nearest y) (hz : Nearest z) (hw : Nearest w)
    (hxy : x ≠ y) (hzw : z ≠ w)
    (hc : ∀ A B, s.cost.quote A B x = B*b ∧ s.cost.quote A B y = B*b ∧
        s.cost.quote A B z = B*a ∧ s.cost.quote A B w = B*1)
    (hb : b = 1 - δ) (ha : a = b * (1 - δ / (2 - δ))) :
    SoloExample s E δ := by
  let u := δ / (2 - δ)
  have h₀ : 0 < u := div_pos hd (by linarith)
  have h₁ : u < 1 := (div_lt_iff₀ (by linarith : 0 < 2 - δ)).mpr (by linarith)
  have hp : 0 < b := by linarith
  have he : 2*b - a = 1 - u := by
    rw [ha, hb]
    unfold u
    have hd' : 0 < 2 - δ := by linarith
    field_simp
    ring
  obtain ⟨hxi, hyi, hzi, hwi⟩ := hc 1 1
  have hx' : x ∈ E := by
    by_contra hn
    linarith [hE.2 x hn]
  have hy' : y ∈ E := by
    by_contra hn
    linarith [hE.2 y hn]
  have hz' : z ∈ E := by
    have hab : a ≤ b := by
      change a = b * (1-u) at ha
      nlinarith
    by_contra hn
    linarith [hE.2 z hn]
  have hw' : w ∉ E := fun h => by linarith [hE.1 w h]
  refine ⟨positive_cut s (by norm_num) le_rfl hd hE, hE, ?_, ?_⟩
  · intro A B t _ _ hs
    obtain ⟨cx, _, _, cw⟩ := hc A B
    have hB : 1 ≤ B := by linarith [hs.2 w hw']
    nlinarith [hs.1 x hx']
  have nearest_pair {i j : Col d} (hi : Nearest i) (hj : Nearest j) :
      ∀ p ∈ ({i,j} : Finset _), Nearest p := by
    simp [hi, hj]
  obtain ⟨F, hf⟩ := simple_reading (nearest_pair hx hy)
  obtain ⟨G, hg⟩ := simple_reading (nearest_pair hz hw)
  refine ⟨_, _, F, G, by simp [hxy], by simp [hzw],
    fun Y => ⟨hf.analytic Y, hg.analytic Y⟩, ?_, ?_, ?_⟩
  · rw [genericRank, hf.on_chart (one_mem _), height_only,
        inter_insert_of_mem hx', inter_singleton_of_mem hy']
    simp [hxy]
  · rw [genericRank, hg.on_chart (one_mem _), height_only,
        inter_insert_of_mem hz', inter_singleton_of_notMem hw']
    simp
  intro budget
  have hm : |observed s F budget - observed s G budget| ≤ u := by
    rw [observed, observed, hf.on_chart (one_mem _), hg.on_chart (one_mem _)]
    apply compare_absolute
    intro A B hA hB
    obtain ⟨cx, cy, cz, cw⟩ := hc A B
    simp only [surplus, sum_insert (show x ∉ ({y} : Finset _) by simp [hxy]),
      sum_insert (show z ∉ ({w} : Finset _) by simp [hzw]), sum_singleton, cx, cy, cz, cw]
    exact pair_gap h₀.le h₁ (hA.trans hB) hp (by linarith) ha he
  obtain ⟨hl, hr⟩ := abs_le.mp hm
  change ∃ y, |y - observed s F budget| ≤ u/2 ∧ |y - observed s G budget| ≤ u/2
  exact ⟨(observed s F budget + observed s G budget)/2, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

end SharpProbe
end

/-! ### SharpSix -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Every gap strictly between zero and one admits an extremal example
using three short simple roots. The intervening unit gaps prevent
other short intervals from joining the cut. -/

open Finset
namespace ThreeRoots

def list (a b : ℝ) : Fin 6 → ℝ :=
  ![1, 1+a, 2+a, 2+a+b, 3+a+b, 3+a+2*b]

def simpleRoot6 (i : Fin 5) : Col 6 :=
  Sum.inr ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ⟩

theorem increasing {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : StrictMono (list a b) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> simp [list] <;> linarith

theorem levels {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (i j : Fin 6) :
    list a b i - list a b j ≤ b ∨ 1 ≤ list a b i - list a b j := by
  fin_cases i <;> fin_cases j <;> simp [list] <;> first | left; linarith | right; linarith

theorem simple_price (s : Spectrum 6) (A B : ℝ) (i : Fin 5) :
    s.cost.quote A B (simpleRoot6 i) = B * (s.exponent i.succ - s.exponent i.castSucc) := by
  rw [Spectrum.cost, simpleRoot6, price_flag, mul_sub]
  rfl

end ThreeRoots

open ThreeRoots in
theorem extremal_six {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    ∃ s : Spectrum 6, ∃ E, SoloExample s E δ := by
  let b := 1 - δ
  let a := b * (1 - δ / (2 - δ))
  have hb : 0 < b := sub_pos.mpr hu
  have ht : 0 < δ / (2 - δ) := div_pos hd (by linarith)
  have hw : δ / (2 - δ) < 1 := (div_lt_iff₀ (by linarith : 0 < 2 - δ)).mpr (by linarith)
  have ha : 0 < a := mul_pos hb (sub_pos.mpr hw)
  have hab : a ≤ b := mul_le_of_le_one_right hb.le (by linarith)
  have hm := increasing ha hb
  have hmin (i : Fin 6) : 1 ≤ list a b i :=
    hm.monotone (show (0 : Fin 6) ≤ i from Fin.zero_le _)
  let s : Spectrum 6 := ⟨list a b, fun i => lt_of_lt_of_le zero_lt_one (hmin i), hm⟩
  let E := univ.filter (fun i => s.cost.quote 1 1 i < 1)
  have hs : Separates (s.cost.quote 1 1) E δ := by
    constructor
    · intro i hin
      have hl := (mem_filter.mp hin).2
      suffices s.cost.quote 1 1 i ≤ b from this
      rcases i with i | i
      · rw [Spectrum.cost, price_point, one_mul] at hl
        exact False.elim ((not_lt.mpr (hmin i)) hl)
      rw [Spectrum.cost, price_flag, one_mul, one_mul] at hl ⊢
      exact (levels ha hab (hi i) (lo i)).resolve_right (not_le.mpr hl)
    intro i hi'
    exact le_of_not_gt fun h => hi' (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine ⟨s, E, two_pairs (x := simpleRoot6 2) (y := simpleRoot6 4) (z := simpleRoot6 0)
    (w := simpleRoot6 1) (a := a) (b := b) hd hu hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl⟩
  all_goals try (unfold Nearest; decide)
  all_goals try decide
  intro A B
  simp only [simple_price]
  change B * ((2+a+b)-(2+a)) = B*b ∧ B * ((3+a+2*b)-(3+a+b)) = B*b ∧
    B * ((1+a)-1) = B*a ∧ B * ((2+a)-(1+a)) = B*1
  exact ⟨by ring, by ring, by ring, by ring⟩

end SharpProbe
end

/-! ### SharpAlone -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Sharp worst case over all cuts and all spectra having a specified
gap. The six-dimensional obstruction uses the same spectrum at all
budgets, including budgets chosen adaptively. -/

open Finset
variable {δ ε : ℝ}

def UniformSolo (δ ε : ℝ) : Prop :=
  ∀ {d : ℕ} (s : Spectrum d) (E : Finset (Col d)),
    Accessible E → Limit s.cost E δ →
    (∃ A B, 0 ≤ A ∧ A ≤ B ∧ Separates (s.cost.quote A B) E δ) → Readable {s} E ε

theorem single_threshold (hp : 0 < δ) (hu : δ < 1) :
    UniformSolo δ ε ↔ 2 * (2 - δ) * ε < δ := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨s, E, hE⟩ := extremal_six hp hu
    obtain ⟨k, l, F, G, _, _, ha, hf, hg, hh⟩ := hE.witnesses
    have hbound : δ / (2 - δ) / 2 ≤ ε := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by linarith : 0 < 2 - δ)]
      linarith
    have he := h s E hE.permitted hE.optimal ⟨1, 1, zero_le_one, le_rfl, hE.margin⟩
      F G (fun Y _ => (ha Y).1) (fun Y _ => (ha Y).2) (by
        intro s' hs z
        obtain rfl := Set.mem_singleton_iff.mp hs
        obtain ⟨y, h₁, h₂⟩ := hh z
        exact ⟨y, h₁.trans hbound, h₂.trans hbound⟩)
    rw [hf, hg] at he
    contradiction
  rintro ht d s E _ _ ⟨A, B, ha, hb, hs⟩
  exact read_single ha hb hp hu.le hs ht

end SharpProbe
end
