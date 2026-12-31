import Readings.Error
import Readings.Inverse

/-! # Approximate realization of a finite menu -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section Units

open Finset

variable {V : Type} {C C' : Costs V} {X X' : Allowance} {r : Table V}
    {a b L A B ε : ℝ} {S T : Finset V}

/-- Per-query normalization of the units of information. -/
structure Scaled (ρ : ℝ) (C C' : Costs V) (X X' : Allowance) : Prop where
  pos : 0 < ρ
  first : ∀ i, C'.first i = ρ * C.first i
  second : ∀ i, C'.second i = ρ * C.second i
  point : X'.point = ρ * X.point
  flag : X'.flag = ρ * X.flag

variable {ρ : ℝ} {I : Finset V → Prop}

theorem Scaled.bill_eq (h : Scaled ρ C C' X X') (a b : ℝ) (S : Finset V) :
    bill C' X' a b S = bill C X (a*ρ) (b*ρ) S := by
  have he : C'.quote a b = C.quote (a*ρ) (b*ρ) := by
    funext i
    simp only [Costs.quote,h.first,h.second,mul_assoc]
  simp only [bill,he,Allowance.spend,h.point,h.flag,mul_assoc]

theorem Scaled.value_eq (h : Scaled ρ C C' X X') (I : Finset V → Prop) :
    value C' I X' = value C I X := by
  suffices offers C' I X' = offers C I X by rw [value,value,this]
  ext t
  constructor
  · rintro ⟨a,b,ha,hb,ht⟩
    refine ⟨a*ρ,b*ρ,mul_nonneg ha h.pos.le,mul_le_mul_of_nonneg_right hb h.pos.le,?_⟩
    intro S hs
    change bill C X _ _ S ≤ t
    rw [← h.bill_eq]
    exact ht S hs
  · rintro ⟨a,b,ha,hb,ht⟩
    refine ⟨a/ρ,b/ρ,div_nonneg ha h.pos.le,div_le_div_of_nonneg_right hb h.pos.le,?_⟩
    intro S hs
    change bill C' X' _ _ S ≤ t
    rw [h.bill_eq,div_mul_cancel₀ _ h.pos.ne',div_mul_cancel₀ _ h.pos.ne']
    exact ht S hs

theorem scale_spectrum {d : ℕ} {s u : Spectrum d}
    (hl : 0 < ρ) (h : ∀ i, u.exponent i = ρ * s.exponent i)
    (hp : X'.point = ρ * X.point) (hf : X'.flag = ρ * X.flag) :
    Scaled ρ s.cost u.cost X X' where
  pos := hl
  point := hp
  flag := hf
  first := by
    rintro (i|j)
    · exact h i
    · exact (mul_zero _).symm
  second := by
    rintro (i|j)
    · exact (mul_zero _).symm
    · change u.exponent (hi j)-u.exponent (lo j) = ρ*(s.exponent (hi j)-s.exponent (lo j))
      rw [h,h,mul_sub]

end Units

section Continuity

variable {V : Type} [Fintype V] {ι : Type*} {l : Filter ι}
    {p : V → ℝ} {f : ι → V → ℝ} {x : ℝ} {v : ι → ℝ}

lemma costError_zero (hf : ∀ i, Tendsto (fun n ↦ f n i) l (𝓝 (p i)))
    (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun n ↦ costError p (f n) x (v n)) l (𝓝 0) := by
  have he : Tendsto (fun n ↦ surplus (f n-p)) l (𝓝 0) := by
    have hp (i : V) : Tendsto (fun n ↦ max ((f n-p) i) 0) l (𝓝 0) := by
      simpa only [Pi.sub_apply,sub_self,max_self] using
        (((hf i).sub_const (p i)).max (tendsto_const_nhds (x := (0:ℝ))))
    simpa only [surplus,Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ (fun i _ ↦ hp i)
  have hg : Tendsto (fun n ↦ surplus (p-f n)) l (𝓝 0) := by
    have hp (i : V) : Tendsto (fun n ↦ max ((p-f n) i) 0) l (𝓝 0) := by
      simpa only [Pi.sub_apply,sub_self,max_self] using
        (((hf i).const_sub (p i)).max (tendsto_const_nhds (x := (0:ℝ))))
    simpa only [surplus,Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ (fun i _ ↦ hp i)
  simpa only [costError,sub_self,add_zero,max_self] using
    (he.sub (hv.sub_const x)).max ((hv.sub_const x).add hg)

theorem deviation_zero {d : ℕ} {s : Spectrum d} {X : Allowance}
    {u : ι → Spectrum d} {Y : ι → Allowance}
    (h : ∀ i, Tendsto (fun n ↦ (u n).exponent i) l (𝓝 (s.exponent i)))
    (hp : Tendsto (fun n ↦ (Y n).point) l (𝓝 X.point))
    (hf : Tendsto (fun n ↦ (Y n).flag) l (𝓝 X.flag)) :
    Tendsto (fun n ↦ deviation s X (u n) (Y n)) l (𝓝 0) := by
  have hi (i : Col d) : Tendsto (fun n ↦ (u n).cost.first i) l (𝓝 (s.cost.first i)) := by
    rcases i with a|a
    · exact h a
    · exact tendsto_const_nhds
  have hj (i : Col d) : Tendsto (fun n ↦ (u n).cost.second i) l (𝓝 (s.cost.second i)) := by
    rcases i with a|a
    · exact tendsto_const_nhds
    · exact (h (SharpProbe.hi a)).sub (h (lo a))
  have h₁ := costError_zero (f := fun n ↦ (u n).cost.second) hj hf
  have h₂ := costError_zero (p := allCost s.cost) (f := fun n ↦ allCost (u n).cost)
    (fun i ↦ (hi i).add (hj i)) (hp.add hf)
  simpa only [deviation,drift,funds,max_self] using h₁.max h₂

end Continuity

section Robust

variable {d k l : ℕ} {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq M]
    {U D : Set (Col d → ℝ)} {s : Spectrum d} {z : Allowance}
    {T W : Trial d Ω M} {F : Mat d → Fin k → ℝ} {G : Mat d → Fin l → ℝ}
    {ε : ℝ}

variable {η y : ℝ}

/-- The measured answer y, with measurement tolerance ε and a separate
allowance η for realization of the nominal query. -/
def Approximate (T : Trial d Ω M) (U : Set (Col d → ℝ))
    (F : Mat d → Fin k → ℝ) (s : Spectrum d) (z : Allowance) (ε η y : ℝ) : Prop :=
  ∃ (v u : Spectrum d) (X Y : Allowance) (ρ L a : ℝ),
    Scaled ρ s.cost v.cost z X ∧ Limit v L ∧ L * deviation v X u Y ≤ η ∧
    Estimates T U u Y F ∧ T.answers U F a ∧ |y-a| ≤ ε

theorem Approximate.near (ha : Approximate T U F s z ε η y) (hu : Domain U)
    (hf : onChart F U) : |y - reading F U s z| ≤ ε + η := by
  obtain ⟨v,u,X,Y,ρ,L,a,he,hl,hh,ht,hq,hya⟩ := ha
  obtain rfl := (ht.answers hu hf _).mp hq
  have he' : reading F U v X = reading F U s z := he.value_eq _
  have hs := (uniform_error hu hf hl X u Y).trans hh
  rw [he'] at hs
  exact (abs_sub_le _ _ _).trans (add_le_add hya hs)

/-- Robust finite menu. The numerical query and the realization can
have different units. Each measurement may use a different trial. -/
theorem robust_menu (hn : 2 ≤ d) (he : 0 ≤ ε) (hp : 0 ≤ η) (hb : ε+η < gap d / 2) :
    ∃ C : Finset (Col d) → Spectrum d, ∀ {k l : ℕ}
      {U D : Set (Col d → ℝ)} {F : Mat d → Fin k → ℝ} {G : Mat d → Fin l → ℝ},
      Domain U → Domain D → onChart F U → onChart G D →
      (∀ E, Accessible E → E.Nonempty → ∀ S ⊆ E, S.Nonempty →
        ∃ (T W : Trial d Ω M) (y : ℝ),
          Approximate T U F (C E) ((C E).cost.total S) ε η y ∧
          Approximate W D G (C E) ((C E).cost.total S) ε η y) →
      ∀ E, Accessible E → localRank F U E = localRank G D E := by
  obtain ⟨C,hC⟩ := Ranks.finite_menu hn (add_nonneg he hp) hb
  refine ⟨C,?_⟩
  intro k l U D F G hu hd hf hg h
  apply hC hu hd hf hg
  intro E hE hn S hs hs'
  obtain ⟨T,W,y,ht,hw⟩ := h E hE hn S hs hs'
  exact ⟨y,ht.near hu hf,hw.near hd hg⟩

end Robust

end Readings
end
