import RenewalApplications

/-! Two or more actual symbols force an extra rigidity. A relation
between different lengths would also give an equal-length relation,
by inserting a suitable letter between its two sides in both orders.
The empty list is allowed. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

variable {A X : Type*} {f : A → X → X} {u v : List A}

theorem interchange (eq : branch f u = branch f v) (w : List A) :
    branch f (u ++ (w ++ v)) = branch f (v ++ (w ++ u)) := by
  funext x
  simp only [branch_append,eq]

theorem distinguish {z : A} (short : u.length < v.length) (avoid : z ≠ v[u.length]) :
    u ++ z :: v ≠ v ++ z :: u := by
  intro e
  have same : (u ++ z :: v)[u.length]? = (v ++ z :: u)[u.length]? := by rw [e]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    List.getElem?_append_left short,List.getElem?_eq_getElem short] at same
  exact avoid (Option.some.inj same)

theorem all_lengths_iff [Nontrivial A] :
    FreeAtLengths f ↔ Function.Injective (branch f) := by
  refine ⟨fun free => ?_,fun inj _ _ _ eq => inj eq⟩
  have noShort {a b : List A} (short : a.length < b.length)
      (eq : branch f a = branch f b) : False := by
    obtain ⟨z,hz⟩ := exists_ne b[a.length]
    exact distinguish short hz (free _ _ (by simp only [List.length_append,List.length_cons]; omega)
      (interchange eq [z]))
  intro a b eq
  rcases lt_trichotomy a.length b.length with lt|same|gt
  · exact (noShort lt eq).elim
  · exact free a b same eq
  exact (noShort gt eq.symm).elim

theorem charge_equal {a : ℝ} (ha : 0 < a) : charge a a = 2*a := by
  have h : bits (a+a) = bits a - 1 := by
    rw [bits,bits,← two_mul,Real.log_mul two_ne_zero ha.ne']
    field_simp [log_two_pos.ne']
    ring
  rw [charge_eq ha ha,h]
  ring

variable [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p]

theorem probability_append (p : Measure A) [IsProbabilityMeasure p] (s t : List A) :
    probability p (s ++ t) = probability p s * probability p t := by
  induction s with
  | nil => simp [probability,Measure.real,draw]
  | cons i w ih => rw [List.cons_append,probability_cons,probability_cons,ih,mul_assoc]

theorem commuting_loss (cost : FiniteLetters p) (pos : ∀ i, 0 < p.real {i})
    (inj : ∀ i, Function.Injective (f i))
    (commute : branch f (u ++ v) = branch f (v ++ u)) (ne : u ++ v ≠ v ++ u) :
    2 * probability p u * probability p v ≤ letterH p - rateBits p f := by
  have h := collision_loss cost pos inj
    (by simp only [List.length_append,add_comm] : (u ++ v).length = (v ++ u).length)
    commute ne
  rw [probability_append,probability_append,mul_comm (probability p v),
    charge_equal (mul_pos (probability_pos p pos u) (probability_pos p pos v)),
    ← mul_assoc] at h
  exact h

/-- A relation with different lengths and any separating symbol
yields a positive explicit rate deficit. -/
theorem different_lengths_loss (cost : FiniteLetters p) (pos : ∀ i, 0 < p.real {i})
    (inj : ∀ i, Function.Injective (f i))
    (eq : branch f u = branch f v) (short : u.length < v.length)
    {z : A} (avoid : z ≠ v[u.length]) :
    2 * probability p u * probability p v * p.real {z} ≤ letterH p - rateBits p f := by
  have h := collision_loss cost pos inj
    (by simp only [List.length_append,List.length_cons]; omega :
      (u ++ z :: v).length = (v ++ z :: u).length)
    (interchange eq [z]) (distinguish short avoid)
  rw [probability_append,probability_append,probability_cons,probability_cons,
    show probability p v * (p.real {z} * probability p u) =
      probability p u * (p.real {z} * probability p v) by ring,
    charge_equal (mul_pos (probability_pos p pos u) (mul_pos (pos z)
      (probability_pos p pos v)))] at h
  exact le_trans (le_of_eq (by ring)) h

namespace Blocks
variable {I Y : Type*} [Finite I] (d : Blocks I) (g : I → X → X) (b : X → Y) (c : Y → X)

/-- When two distinct returns are possible, equality rules out
all relations among actual return maps, including those involving
the empty product or different positive numbers of returns. -/
theorem raw_eq_injective [Nontrivial (Merged (run g b c))]
    (bij : ∀ w, Function.Bijective (run g b c w)) :
    rateBits d.raw (alphabet g b c) = d.chance * letterH (d.returns g b c) ↔
      Function.Injective (branch (Merged.act (f := run g b c))) :=
  (d.raw_eq_iff g b c bij).trans all_lengths_iff

end Blocks
end Renewal
end
