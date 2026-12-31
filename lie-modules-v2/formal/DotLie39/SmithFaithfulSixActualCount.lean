import DotLie39.SmithFaithfulSixActualOrbits

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Dynkin
open CycleCount
open scoped Classical

/-- All representatives of a checked block have the same true
cyclic return exponent, not just the selected block head. -/
theorem blocks_return_phase_all_sites:blocks.all (fun b=>
    b.all (fun w=>decide (returnPhase b=w[(6-b.length)%6]?.getD 0)))=true:=by decide

theorem actual_return_at_orbit_out (b:Block):
    (normalizeExponent ((blockOrbitEquiv b).out.val*longCycle^(len (blockOrbitEquiv b)))).val
      =returnPhase b.val:=by
  let o:=blockOrbitEquiv b
  have HW:wordOf o.out.val∈b.val:=orbit_word_mem_block o.out b (orbit_out o)
  have H:=List.all_eq_true.mp blocks_return_phase_all_sites b.val b.property
  have HE:=decide_eq_true_eq.mp (List.all_eq_true.mp H (wordOf o.out.val) HW)
  have Hlen:len o≤6:=Nat.le_of_dvd (by decide) (len_dvd (by decide) o)
  change (normalizeExponent (o.out.val*longCycle^(len o))).val=_
  rw [actual_return_first_exponent _ _ Hlen]
  rw [actual_block_orbit_len]
  exact HE.symm

/-- The concrete faithful-character admissibility predicate on
the actual original long-cycle orbit, read via its cyclic exponent. -/
def ActualGood(o:Orbit 6 Normalized):Prop:=
  (normalizeExponent (o.out.val*longCycle^(len o))).val=(len o)%6

theorem actual_good_iff (b:Block):
    ActualGood (blockOrbitEquiv b)↔admissible b.val=true:=by
  unfold ActualGood admissible
  rw [actual_return_at_orbit_out,actual_block_orbit_len,beq_iff_eq]

theorem nat_card_list_subtype {T:Type*}[DecidableEq T](l:List T)(h:l.Nodup):
    Nat.card {x:T//x∈l}=l.length:=by
  classical
  let S:=l.toFinset
  let e:{x:T//x∈l}≃↥S:=
    {toFun:=fun x=>⟨x.val,List.mem_toFinset.mpr x.property⟩
     invFun:=fun x=>⟨x.val,List.mem_toFinset.mp x.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup h]

theorem actual_orbit_card:Nat.card (Orbit 6 Normalized)=24:=by
  rw [←Nat.card_congr blockOrbitEquiv]
  exact (nat_card_list_subtype blocks (by decide)).trans blocks_length

/-- General count transfer for the verified list of actual
orbits, with a tested block predicate and its true orbit reading. -/
theorem actual_orbit_filter_count (test:List (List ℕ)→Bool)
    (P:Orbit 6 Normalized→Prop)
    (h:∀b:Block,test b.val=true↔P (blockOrbitEquiv b)):
    Nat.card {o:Orbit 6 Normalized//P o}=(blocks.filter test).length:=by
  classical
  let E:{b:List (List ℕ)//b∈blocks.filter test}≃{o:Orbit 6 Normalized//P o}:=
    Equiv.ofBijective (fun b=>⟨blockOrbitEquiv ⟨b.val,(List.mem_filter.mp b.property).1⟩,
      (h ⟨b.val,(List.mem_filter.mp b.property).1⟩).mp (List.mem_filter.mp b.property).2⟩) (by
      constructor
      · intro a b he
        apply Subtype.ext
        have HE: blockOrbitEquiv (⟨a.val,(List.mem_filter.mp a.property).1⟩:Block)=
            blockOrbitEquiv (⟨b.val,(List.mem_filter.mp b.property).1⟩:Block):=congrArg Subtype.val he
        exact congrArg (fun z:Block=>z.val) (blockOrbitEquiv.injective HE)
      · intro o
        obtain ⟨b,hb⟩:=blockOrbitEquiv.surjective o.val
        have HP:P (blockOrbitEquiv b):=hb.symm ▸ o.property
        refine ⟨⟨b.val,List.mem_filter.mpr ⟨b.property,(h b).mpr HP⟩⟩,?_⟩
        exact Subtype.ext hb)
  rw [←Nat.card_congr E]
  exact nat_card_list_subtype _ (List.Nodup.filter _ (by decide:blocks.Nodup))

theorem actual_good_card:Nat.card {o:Orbit 6 Normalized//ActualGood o}=22:=by
  rw [actual_orbit_filter_count admissible ActualGood (fun b=>(actual_good_iff b).symm)]
  exact goodBlocks_length

theorem actual_lost_two_card:
    Nat.card {o:Orbit 6 Normalized//ActualGood o ∧ 2∣mult o}=3:=by
  rw [actual_orbit_filter_count (fun b=>admissible b && decide (2∣6/b.length))
    (fun o=>ActualGood o ∧ 2∣mult o) (fun b=>by
      simp only [Bool.and_eq_true,decide_eq_true_eq,←actual_good_iff]
      unfold mult;rw [actual_block_orbit_len])]
  decide

theorem actual_lost_three_card:
    Nat.card {o:Orbit 6 Normalized//ActualGood o ∧ 3∣mult o}=2:=by
  rw [actual_orbit_filter_count (fun b=>admissible b && decide (3∣6/b.length))
    (fun o=>ActualGood o ∧ 3∣mult o) (fun b=>by
      simp only [Bool.and_eq_true,decide_eq_true_eq,←actual_good_iff]
      unfold mult;rw [actual_block_orbit_len])]
  decide

end DotLie39.SmithFaithfulSix
