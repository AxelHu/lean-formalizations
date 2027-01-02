import STSelection

/-! # Critical Hausdorff measure by avoiding a countable cover -/


noncomputable section
open Filter Set Topology
open scoped NNReal ENNReal

namespace Simultaneous


namespace Avoid

structure Room (C : Family) where
  a : ℝ
  r : ℝ
  pos : 0 < r
  space : C.budget (Icc a (a+r)) C.d (r/16)

def Room.carrier {C : Family} (P : Room C) := Icc P.a (P.a+P.r)

def steps (C : Family) (T : ℕ → Set ℝ) :=
  ∀ (P : Room C) (j : ℕ), ∃ Q : Room C, Q.carrier ⊆ P.carrier ∧
    C.clear Q.carrier j ∧ Q.carrier ⊆ T j

theorem escape {C : Family} {T : ℕ → Set ℝ} (P : Room C) (h : steps C T) :
    ¬ (P.carrier ∩ ⋂ i, T i ⊆ ⋃ i, C.E i) := by
  choose next hnext using h
  let Q (n : ℕ) := Nat.rec (motive := fun _ => Room C) P (fun j V => next V j) n
  have hsub (n) : (Q (n+1)).carrier ⊆ (Q n).carrier := (hnext (Q n) n).1
  have ne (n) : (Q n).carrier.Nonempty :=
    ⟨_,le_rfl,le_add_of_nonneg_right (Q n).pos.le⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (Q n).carrier) hsub ne isCompact_Icc (fun _ => isClosed_Icc)
  have he := mem_iInter.mp hx
  have ht : x ∈ ⋂ i, T i :=
    mem_iInter.mpr fun j => (hnext (Q j) j).2.2 (he (j+1))
  intro hall
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hall ⟨he 0,ht⟩)
  exact (hnext (Q (i+1)) (i+1)).2.1 i (Nat.lt_succ_self i) ⟨x,he (i+1+1),hi⟩

end Avoid

namespace Avoid

open MeasureTheory

theorem fine_cover {X : Set ℝ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    {k : ℝ≥0} (ht : Measure.hausdorffMeasure s X < k) :
    ∃ C : Family, (X ⊆ ⋃ i, C.E i) ∧ Summable (C.charge s) ∧
      C.budget Set.univ (C.charge s) k ∧ ∀ i, C.d i ≤ L := by
  rw [Measure.hausdorffMeasure_apply] at ht
  have hsup := (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
      ⨅ (t : ℕ → Set ℝ) (_ : X ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s)
      (ENNReal.ofReal L) (ENNReal.ofReal_pos.mpr hL)).trans_lt ht
  obtain ⟨t,ht⟩ := iInf_lt_iff.mp hsup
  obtain ⟨hcover,ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨hd,ht⟩ := iInf_lt_iff.mp ht
  have he : ∑' n, Metric.ediam (t n) ^ s < k := by
    apply lt_of_le_of_lt _ ht
    apply ENNReal.tsum_le_tsum
    intro n
    rcases (t n).eq_empty_or_nonempty with h | h
    · rw [h, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs]
      exact bot_le
    · exact le_iSup (fun _ : (t n).Nonempty => Metric.ediam (t n) ^ s) h
  have hne (i) : Metric.ediam (t i) ≠ ∞ := ((hd i).trans_lt ENNReal.ofReal_lt_top).ne
  let C : Family := ⟨t,fun i => (Metric.ediam (t i)).toReal,
    fun _ => ENNReal.toReal_nonneg,by
      intro i x hx y hy
      have h := ENNReal.toReal_mono (hne i) (Metric.edist_le_ediam_of_mem hx hy)
      rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at h⟩
  have hf : Summable (C.charge s) := by
    have h := ENNReal.summable_toReal (he.trans (ENNReal.coe_lt_top)).ne
    change Summable (fun i => (Metric.ediam (t i)).toReal ^ s)
    simpa only [ENNReal.toReal_rpow] using h
  refine ⟨C,hcover,hf,?_,fun i => ?_⟩
  · intro F _
    have hle : (∑' i, C.charge s i) ≤ (k:ℝ) := by
      have ho : ENNReal.ofReal (∑' i, C.charge s i) ≤ k := by
        rw [ENNReal.ofReal_tsum_of_nonneg (f := C.charge s) (fun i => Real.rpow_nonneg (C.nonneg i) s) hf]
        apply le_trans _ he.le
        apply ENNReal.tsum_le_tsum
        intro i
        change ENNReal.ofReal ((Metric.ediam (t i)).toReal ^ s) ≤ _
        rw [ENNReal.toReal_rpow]
        exact ENNReal.ofReal_toReal_le
      exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp ho
    exact (hf.sum_le_tsum F (fun i _ => Real.rpow_nonneg (C.nonneg i) s)).trans hle
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd i)).trans
      (ENNReal.toReal_ofReal hL.le).le

theorem infinite {T : ℕ → Set ℝ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (h : ∀ C : Family, Summable (C.charge s) → steps C T)
    (a R : ℝ) (hR : 0 < R) :
    Measure.hausdorffMeasure s (Icc a (a+R) ∩ ⋂ i, T i) = ∞ := by
  by_contra hsmall
  obtain ⟨k,hk,_⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hsmall)
  let L := (R/(16*((k:ℝ)+1)))^((1-s)⁻¹)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨C,hcover,hf,hb,hd⟩ := fine_cover hs hL hk
  have hm : L^(1-s)*(k:ℝ) ≤ R/16 := by
    unfold L
    rw [Real.rpow_inv_rpow (by positivity) (sub_pos.mpr hs').ne']
    field_simp
    linarith
  have hroom : C.budget (Icc a (a+R)) C.d (R/16) := by
    apply C.length_budget hs'.le hL _ (fun i _ => hd i) hm
    intro F hF
    apply hb F
    intro i hi
    obtain ⟨x,_,hx⟩ := hF i hi
    exact ⟨x,Set.mem_univ _,hx⟩
  exact escape ⟨a,R,hR,hroom⟩ (h C hf) hcover

end Avoid

namespace Avoid

/-- A requirement is admissible if, in every room, it leaves a smaller
room avoiding any prescribed finite prefix of a summable family. -/
def rich (s : ℝ) (S : Set ℝ) :=
  ∀ C : Family, Summable (C.charge s) → ∀ (P : Room C) (j : ℕ),
    ∃ Q : Room C, Q.carrier ⊆ P.carrier ∧ C.clear Q.carrier j ∧ Q.carrier ⊆ S

def tail (T : ℕ → Set ℝ) (N : ℕ) := {x | ∃ n ≥ N, x ∈ T n}

theorem all_tails {T : ℕ → ℕ → Set ℝ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (h : ∀ i N, rich s (tail (T i) N)) (a R : ℝ) (hR : 0 < R) :
    MeasureTheory.Measure.hausdorffMeasure s
      (Icc a (a+R) ∩ ⋂ i, infinitelyOften (T i)) = ∞ := by
  let G (j : ℕ) := tail (T j.unpair.1) j.unpair.2
  have hstep (C : Family) (hf : Summable (C.charge s)) : steps C G :=
    fun P j => h _ _ C hf P j
  have sub : (⋂ j, G j) ⊆ (⋂ i, infinitelyOften (T i)) := by
    intro x hx
    apply mem_iInter.mpr
    intro i N
    simpa only [G, Nat.unpair_pair] using mem_iInter.mp hx (Nat.pair i N)
  exact top_unique ((infinite hs hs' hstep a R hR).ge.trans
    (MeasureTheory.measure_mono (inter_subset_inter (Subset.rfl) sub)))

theorem single_tail {T : ℕ → Set ℝ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (h : ∀ N, rich s (tail T N)) (a R : ℝ) (hR : 0 < R) :
    MeasureTheory.Measure.hausdorffMeasure s
      (Icc a (a+R) ∩ infinitelyOften T) = ∞ := by
  simpa only [iInter_const] using
    all_tails (T := fun _ => T) hs hs' (fun _ => h) a R hR

end Avoid

namespace Avoid

theorem one {s κ : ℝ} {S : Set ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hκ : 0 < κ)
    (h : ∀ η : ℝ, 0 < η → ∃ e l : ℝ, 0 < e ∧ e ≤ η ∧ 0 < l ∧
      mesh S e l ∧ κ*e ≤ l^s/16) : rich s S := by
  intro C hf P j
  obtain ⟨η,hη,h₁⟩ := C.first hf P.pos hκ P.space j
  obtain ⟨e,l,he,he',hl,hm,hcost⟩ := h η hη
  obtain ⟨b,hb,hsub,hclear,hb'⟩ := h₁ S e l he he' hm
  exact ⟨⟨b,l,hl,C.reduced hs hs' hl hb' hcost⟩,hb,hclear,hsub⟩

theorem two {s κ : ℝ} {W : Set ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hκ : 0 < κ)
    (h : ∀ η : ℝ, 0 < η → ∃ S T : Set ℝ, S ∩ T ⊆ W ∧
      ∃ e l f r : ℝ, 0 < e ∧ e ≤ η ∧ 0 < l ∧ 0 < f ∧ 16*f ≤ l ∧ 0 < r ∧
      mesh S e l ∧ mesh T f r ∧ κ*e ≤ l^s/16 ∧ 128*f*(κ*e) ≤ l*(r^s/16)) :
    rich s W := by
  intro C hf P j
  obtain ⟨η,hη,h₁⟩ := C.first hf P.pos hκ P.space j
  obtain ⟨S,T,hsub,e,l,f,r,he,he',hl,hf,hf',hr,hS,hT,hcost,hcost'⟩ := h η hη
  obtain ⟨b,hb,hbS,hclear,hb'⟩ := h₁ S e l he he' hS
  obtain ⟨c,hc,hcT,_,hc'⟩ := C.pick (C.reduced hs hs' hl hb' hcost)
    (C.cap_budget hb' (r^s/16)) hT hf hf' (by positivity) hcost'
  refine ⟨⟨c,r,hr,C.reduced hs hs' hr hc' le_rfl⟩,hc.trans hb,?_,
    (subset_inter (hc.trans hbS) hcT).trans hsub⟩
  rintro i hi ⟨x,hx,hx'⟩
  exact hclear i hi ⟨x,hc hx,hx'⟩

end Avoid

namespace Avoid

theorem one_level {s C D u v : ℝ} {T : ℕ → Set ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hC : 0 < C) (hD : 0 < D)
    (hu : 0 < u) (hv : 0 < v) (hu' : u < 1) (hsep : u ≤ v^s)
    (hm : ∀ N : ℕ, ∃ n ≥ N, mesh (T n) (C*u^n) (D*v^n)) (j : ℕ) :
    rich s (tail T j) := by
  apply one hs hs' (by positivity : 0 < D^s/(16*C))
  intro η hη
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_absorb hu.le hu' (C/η))
  obtain ⟨n,hn,hn'⟩ := hm (max N j)
  have hb := hN n (le_trans (le_max_left _ _) hn)
  rw [one_pow, div_mul_eq_mul_div, div_le_one hη] at hb
  refine ⟨C*u^n,D*v^n,by positivity,hb,by positivity,?_,?_⟩
  · intro a
    obtain ⟨b,hb,hb',hsub⟩ := hn' a
    exact ⟨b,hb,hb',fun x hx => ⟨n,le_trans (le_max_right _ _) hn,hsub hx⟩⟩
  · rw [Real.mul_rpow hD.le (pow_pos hv _).le, pow_then_rpow hv]
    field_simp
    exact pow_le_pow_left₀ hu.le hsep n

theorem two_levels {s u v w z : ℝ} {S T : ℕ → Set ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (hu' : u < 1) (hsep : u ≤ v^s) (hw' : w < v) (hsep' : w*u/v ≤ z^s)
    (hm : ∀ n : ℕ, mesh (S n) (u^n) (v^n))
    (hm' : ∀ n : ℕ, mesh (T n) (w^n) (z^n)) (j : ℕ) :
    rich s (tail (fun n => S n ∩ T n) j) := by
  apply two hs hs' (by norm_num : (0:ℝ) < 1/2048)
  intro η hη
  obtain ⟨n,hj,h₁,h₂⟩ := ((eventually_ge_atTop j).and
    ((eventually_absorb hu.le hu' (1/η)).and (eventually_absorb hw.le hw' 16))).exists
  rw [one_pow, div_mul_eq_mul_div, one_mul, div_le_one hη] at h₁
  refine ⟨S n,T n,fun x hx => ⟨n,hj,hx⟩,u^n,v^n,w^n,z^n,by positivity,h₁,
    by positivity,by positivity,h₂,by positivity,hm n,hm' n,?_,?_⟩
  · rw [pow_then_rpow hv]
    linarith [pow_le_pow_left₀ hu.le hsep n,pow_pos hu n]
  · rw [pow_then_rpow hz]
    have he := pow_le_pow_left₀ (by positivity) hsep' n
    rw [div_pow, mul_pow,div_le_iff₀ (pow_pos hv n)] at he
    linarith

end Avoid

end Simultaneous
