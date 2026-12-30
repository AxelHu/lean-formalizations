import JointProgram

/-!
Construct prices attaining the joint bound. Exhausting the linear
budget first can increase the second price without increasing the
remaining bill. This is the extra case absent in the one-budget proof.
-/

noncomputable section
namespace FlagRecovery.Joint
variable {l : List Item} {x : Item} {a j b s A B : ℝ}

def Certificate (l : List Item) (j b v : ℝ) :=
  ∃ A B : ℝ, 0 ≤ A ∧ A ≤ B ∧ B ≤ 1/v ∧ bill l j b A B ≤ value l j b

theorem spend_total (o : Ordered (x::l)) (hj : 0 ≤ j) (hb : 0 ≤ b)
    (spent : pay x j b = j) :
    Certificate (x::l) j b x.cost := by
  have lo : ∀ y ∈ x::l, x.cost ≤ y.cost := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact le_rfl
    exact (List.pairwise_cons.mp o).1 _ m
  refine ⟨1/x.cost,1/x.cost,one_div_nonneg.mpr x.pos.le,le_rfl,le_rfl,?_⟩
  have nn := value_nn l (capacity x hj hb).2.2.1 (capacity x hj hb).2.2.2
  rw [bill,no_fee x.pos lo,sub_self,zero_mul,add_zero,add_zero,value]
  rw [spent] at nn ⊢
  rw [div_mul_eq_mul_div,one_mul]
  exact le_add_of_nonneg_right nn

theorem spend_full (paid : pay x j b = x.cost)
    (next : Certificate l (j-pay x j b) (b-extra x (pay x j b)) x.cost) :
    Certificate (x::l) j b x.cost := by
  obtain ⟨A,B,an,ab,cap,good⟩ := next
  refine ⟨A,B,an,ab,cap,?_⟩
  have le : price x A B * x.cost ≤ 1 := by
    apply (le_div_iff₀ x.pos).mp
    exact (show price x A B ≤ B by unfold price; split; exact le_rfl; exact ab).trans cap
  rw [bill_step x l j b A B (pay x j b),value,max_eq_left (sub_nonneg.mpr le)]
  exact add_le_add (by rw [paid,div_self x.pos.ne']; linarith) good

theorem spend_flags (flag : x.flag = true) (paid : pay x j b = b)
    (next : Certificate l (j-pay x j b) (b-extra x (pay x j b)) x.cost) :
    Certificate (x::l) j b x.cost := by
  obtain ⟨A,B,an,ab,cap,good⟩ := next
  refine ⟨A,1/x.cost,an,ab.trans cap,le_rfl,?_⟩
  rw [bill_step x l j b A (1/x.cost) (pay x j b),value]
  apply add_le_add
  · rw [price,if_pos flag,one_div_mul_cancel x.pos.ne',sub_self,max_self,add_zero,div_mul_eq_mul_div,one_mul]
  · apply le_trans _ good
    rw [paid,extra,if_pos flag,sub_self,bill,bill,mul_zero,mul_zero]
    exact add_le_add le_rfl (upper l A cap)

theorem best (o : Ordered l) (hj : 0 ≤ j) (hb : 0 ≤ b)
    {v : ℝ} (pos : 0 < v) (low : ∀ x ∈ l, v ≤ x.cost) : Certificate l j b v := by
  induction l generalizing v j b with
  | nil =>
    exact ⟨0,0,le_rfl,le_rfl,one_div_nonneg.mpr pos.le, by simp [bill,value,remainder]⟩
  | cons x l ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp o
    obtain ⟨_,_,left,right⟩ := capacity x hj hb
    have h := ih tail left right x.pos first
    have here : Certificate (x::l) j b x.cost := by
      by_cases full : pay x j b = x.cost
      · exact spend_full full h
      by_cases paid : pay x j b = j
      · exact spend_total o hj hb paid
      have eq : pay x j b = if x.flag then min j b else j :=
        (min_choice x.cost _).resolve_left full
      by_cases flag : x.flag = true
      · rw [if_pos flag] at eq
        exact spend_flags flag (eq.trans ((min_choice j b).resolve_left
          fun e => paid (eq.trans e))) h
      rw [if_neg flag] at eq
      exact (paid eq).elim
    obtain ⟨A,B,an,ab,cap,good⟩ := here
    exact ⟨A,B,an,ab,cap.trans (one_div_le_one_div_of_le pos (low _ List.mem_cons_self)),good⟩

theorem exact_joint (o : Ordered l) (hj : 0 ≤ j) (hb : 0 ≤ b) :
    let v := ∫ t, information l j b t
    IsGreatest {s | Allocation l j b s} v ∧
    IsLeast {z | ∃ A B : ℝ, 0 ≤ A ∧ A ≤ B ∧ z = bill l j b A B} v := by
  dsimp only
  rw [(integral o hj hb).2]
  obtain ⟨u,pos,low⟩ : ∃ u : ℝ, 0 < u ∧ ∀ x ∈ l, u ≤ x.cost := by
    cases l with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons x l =>
      refine ⟨x.cost,x.pos,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · exact le_rfl
      exact (List.pairwise_cons.mp o).1 _ m
  obtain ⟨A,B,an,ab,_,good⟩ := best o hj hb pos low
  have yes := feasible l hj hb
  refine ⟨⟨yes, fun s h => (weak h an ab).trans good⟩,
    ⟨⟨A,B,an,ab,le_antisymm (weak yes an ab) good⟩,?_⟩⟩
  rintro _ ⟨C,D,hc,hd,rfl⟩
  exact weak yes hc hd

end FlagRecovery.Joint
