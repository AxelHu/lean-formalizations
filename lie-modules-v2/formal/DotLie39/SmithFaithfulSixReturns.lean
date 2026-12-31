import DotLie39.SmithFaithfulSixAction

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Dynkin
open Function
open scoped Classical

/-- Iterate actual right multiplication, with normalization only
at the end. The canonical words follow the checked transition. -/
theorem wordOf_actual_iterate (x:Normalized)(n:ℕ):
    wordOf (normalize (x.val*longCycle^n))=(step^[n]) (wordOf x.val):=by
  induction n with
  | zero =>
    rw [pow_zero,mul_one,normalize_of_first _ x.property,Function.iterate_zero_apply]
  | succ k ih =>
    rw [pow_succ,←mul_assoc,←normalize_right_mul,wordOf_actual_step,ih,Function.iterate_succ_apply']

/-- The actual exponent of the left cyclic correction at a
positive return is the first letter of the raw rotated word. -/
theorem actual_return_first_exponent (g:Sn 6)(n:ℕ)(hn:n≤6):
    (normalizeExponent (g*longCycle^n)).val=
      (wordOf g)[(6-n)%6]?.getD 0:=by
  have hj:(6-n)%6<6:=Nat.mod_lt _ (by decide)
  have HC:(longCycle^n) firstLetter=letterSix ⟨(6-n)%6,hj⟩:=by
    by_cases he:n=6
    · subst n
      rw [show longCycle^6=1 from Kly.full_period (by decide)]
      rfl
    · let i:Fin 6:=⟨n,by omega⟩
      have H:=longCycle_pow_letter i 0
      apply letterSix.symm.injective
      apply Fin.ext
      simpa [i,firstLetter] using H
  unfold wordOf normalizeExponent
  rw [List.getElem?_ofFn]
  simp only [hj,dite_true,Option.getD_some]
  change (letterSix.symm (g ((longCycle^n) firstLetter))).val=_
  rw [HC]
  rfl

/-- Independent period check including every proper positive
return test and the true returned cyclic-translation exponent. -/
def returnValid (b:List (List ℕ)):Bool:=
  match b with
  | []=>false
  | w::_=>decide (0<b.length ∧ b.length≤6) &&
    decide ((step^[b.length]) w=w) &&
    (List.range b.length).all (fun j=>decide (j=0 ∨ (step^[j]) w≠w)) &&
    decide (returnPhase b=w[(6-b.length)%6]?.getD 0)

theorem all_blocks_returns:blocks.all returnValid=true:=by decide

/-- Every certified nonempty block has a representative in the
actual original cosets. Its first positive right long-cycle
return is the certified length and its cyclic correction
exponent is exactly the certified return phase. -/
theorem actual_block_first_return (w:List ℕ)(xs:List (List ℕ))
    (hb:w::xs∈blocks):
    ∃x:Normalized,wordOf x.val=w ∧
      normalize (x.val*longCycle^(w::xs).length)=x.val ∧
      (∀j:ℕ,0<j→j<(w::xs).length→normalize (x.val*longCycle^j)≠x.val) ∧
      (normalizeExponent (x.val*longCycle^(w::xs).length)).val=returnPhase (w::xs):=by
  have HW:w∈words:=blocks_partition.mem_iff.mp (List.mem_flatten.mpr ⟨w::xs,hb,by simp⟩)
  obtain ⟨g,hg,hw⟩:=actual_normalized_of_word w HW
  let x:Normalized:=⟨g,hg⟩
  have H:=List.all_eq_true.mp all_blocks_returns (w::xs) hb
  simp only [returnValid,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨hsize,hret⟩,hsmall⟩,hphase⟩:=H
  refine ⟨x,hw,?_,?_,?_⟩
  · apply wordOf_injective
    rw [wordOf_actual_iterate,hw]
    exact hret
  · intro j hj hlt he
    have HJ:=decide_eq_true_eq.mp (List.all_eq_true.mp hsmall j (List.mem_range.mpr hlt))
    have HE:=congrArg wordOf he
    rw [wordOf_actual_iterate,hw] at HE
    exact (HJ.resolve_left (by omega)) HE
  · rw [actual_return_first_exponent _ _ hsize.2,hw]
    exact hphase.symm

/-- Actual right-coset label cardinal. -/
theorem normalized_card:Fintype.card Normalized=120:=by
  rw [Fintype.card_congr normalizedWordEquiv]
  classical
  let S:=words.toFinset
  have H:∀w:List ℕ,w∈S↔w∈words:=by intro w;exact List.mem_toFinset
  let e:{w:List ℕ//w∈words}≃↥S:=
    {toFun:=fun w=>⟨w.val,(H w.val).mpr w.property⟩
     invFun:=fun w=>⟨w.val,(H w.val).mp w.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  rw [Fintype.card_congr e,Fintype.card_coe,List.toFinset_card_of_nodup words_nodup,words_length]

/-- Numerical invariant-factor readout of the verified orbit
census and the degree-two integral basis of the faithful sixth
cyclotomic coefficient order. This is the arithmetic readout
for the existing orbit formula, not a new matrix equivalence. -/
def predictedSmith : List ℕ:=List.replicate 38 1++List.replicate 4 2++List.replicate 2 6

theorem predictedSmith_length:predictedSmith.length=2*goodBlocks.length:=by decide
theorem predictedSmith_two_count:
    (predictedSmith.filter (fun a=>decide (2∣a))).length=2*(
      goodBlocks.filter (fun b=>decide (2∣6/b.length))).length:=by decide
theorem predictedSmith_three_count:
    (predictedSmith.filter (fun a=>decide (3∣a))).length=(
      goodBlocks.filter (fun b=>decide (3∣6/b.length))).length:=by decide
theorem predictedSmith_counts:
    predictedSmith.count 1=38 ∧ predictedSmith.count 2=4 ∧
    predictedSmith.count 6=2 ∧ predictedSmith.length=44:=by decide

end DotLie39.SmithFaithfulSix
