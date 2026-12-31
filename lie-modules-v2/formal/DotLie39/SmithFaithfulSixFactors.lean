import DotLie39.SmithFaithfulSixActualCount

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices

/-- Integer factor-count algebra for any list of positive divisors
of six. This is separate from proving those are the Smith factors
of a particular operator. -/
theorem divisor_six_count_identities (l:List ℕ)(h:∀a∈l,0<a ∧ a∣6):
    l.length=l.count 1+l.count 2+l.count 3+l.count 6 ∧
    (l.filter (fun a=>decide (2∣a))).length=l.count 2+l.count 6 ∧
    (l.filter (fun a=>decide (3∣a))).length=l.count 3+l.count 6:=by
  induction l with
  | nil => decide
  | cons a l ih =>
    have H:=h a (by simp)
    have Hle:a≤6:=Nat.le_of_dvd (by decide) H.2
    have Ht:∀b∈l,0<b ∧ b∣6:=fun b hb=>h b (by simp [hb])
    obtain ⟨H0,H2,H3⟩:=ih Ht
    interval_cases a <;> simp_all only [List.length_cons,List.count_cons,List.filter_cons,
      decide_eq_true_eq,beq_iff_eq] <;> norm_num at * <;> omega

/-- The divisibility-ordered invariant factors of a rank-44
integer Smith form, with squarefree torsion killed by six and
the two primary counts, are forced: no factor of size three
or any other missing type can occur. -/
theorem forced_smith_six_counts (l:List ℕ)
    (h:∀a∈l,0<a ∧ a∣6)(hchain:l.Pairwise (·∣·))
    (hr:l.length=44)
    (h2:(l.filter (fun a=>decide (2∣a))).length=6)
    (h3:(l.filter (fun a=>decide (3∣a))).length=2):
    l.count 1=38 ∧ l.count 2=4 ∧ l.count 3=0 ∧ l.count 6=2:=by
  obtain ⟨H0,H2,H3⟩:=divisor_six_count_identities l h
  have hm2:2∈l:=List.count_pos_iff.mp (by omega)
  have hn3:3∉l:=by
    intro hm3
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hm2
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp hm3
    have hij:i≠j:=by intro he;rw [he,hj] at hi;omega
    rcases lt_or_gt_of_ne hij with hlt|hgt
    · have H:=List.pairwise_iff_get.mp hchain i j hlt
      rw [hi,hj] at H
      norm_num at H
    · have H:=List.pairwise_iff_get.mp hchain j i hgt
      rw [hi,hj] at H
      norm_num at H
  have HC:l.count 3=0:=List.count_eq_zero.mpr hn3
  omega

/-- Conditional only on the actual integer Smith bridge:
the verified actual orbit counts give the requested numbers.
The representation/lattice hypotheses of that bridge are not
asserted by this numerical module. -/
theorem smith_counts_from_actual_orbits (l:List ℕ)
    (h:∀a∈l,0<a ∧ a∣6)(hchain:l.Pairwise (·∣·))
    (hr:l.length=2*Nat.card {o:CycleCount.Orbit 6 Normalized//ActualGood o})
    (h2:(l.filter (fun a=>decide (2∣a))).length=
      2*Nat.card {o:CycleCount.Orbit 6 Normalized//ActualGood o ∧ 2∣CycleCount.mult o})
    (h3:(l.filter (fun a=>decide (3∣a))).length=
      Nat.card {o:CycleCount.Orbit 6 Normalized//ActualGood o ∧ 3∣CycleCount.mult o}):
    l.count 1=38 ∧ l.count 2=4 ∧ l.count 3=0 ∧ l.count 6=2:=by
  apply forced_smith_six_counts l h hchain
  · rw [hr,actual_good_card]
  · rw [h2,actual_lost_two_card]
  · rw [h3,actual_lost_three_card]

end DotLie39.SmithFaithfulSix
