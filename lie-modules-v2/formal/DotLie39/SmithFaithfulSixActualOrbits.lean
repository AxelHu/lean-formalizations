import DotLie39.SmithFaithfulSixReturns

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Dynkin
open CycleCount
open Function MulAction
open scoped Classical

/-- All members of each checked block are its forward iterates
and all six cyclic shifts stay in that same block. -/
theorem blocks_iterates:blocks.all (fun b=>
    decide (List.iterate step (b.head?.getD []) b.length=b))=true:=by decide

theorem blocks_closed_six:blocks.all (fun b=>
    (List.range 7).all (fun j=>decide ((step^[j]) (b.head?.getD [])∈b)))=true:=by decide

abbrev Block := {b:List (List ℕ)//b∈blocks}

theorem block_nonempty (b:Block):b.val≠[]:=by
  intro he
  have H:=List.all_eq_true.mp blocks_cycles b.val b.property
  rw [he] at H
  contradiction

theorem block_head_mem (b:Block):b.val.head?.getD []∈b.val:=by
  cases h:b.val with
  | nil => exact (block_nonempty b h).elim
  | cons w xs => simp

theorem block_head_actual (b:Block):b.val.head?.getD []∈words:=
  blocks_partition.mem_iff.mp (List.mem_flatten.mpr ⟨b.val,b.property,block_head_mem b⟩)

/-- Actual normalized representative of the first word of a block. -/
noncomputable def blockRep (b:Block):Normalized:=
  normalizedWordEquiv.symm ⟨b.val.head?.getD [],block_head_actual b⟩

theorem blockRep_word (b:Block):wordOf (blockRep b).val=b.val.head?.getD []:=
  congrArg Subtype.val (normalizedWordEquiv.apply_symm_apply _)

theorem blockRep_returns (b:Block):
    normalize ((blockRep b).val*longCycle^b.val.length)=(blockRep b).val ∧
    (∀j:ℕ,0<j→j<b.val.length→normalize ((blockRep b).val*longCycle^j)≠(blockRep b).val) ∧
    (normalizeExponent ((blockRep b).val*longCycle^b.val.length)).val=returnPhase b.val:=by
  cases h:b.val with
  | nil => exact (block_nonempty b h).elim
  | cons w xs =>
    have H:=actual_block_first_return w xs (h ▸ b.property)
    obtain ⟨x,hx,hr,hp,he⟩:=H
    have Hrep:x=blockRep b:=by
      apply Subtype.ext
      apply wordOf_injective
      rw [hx,blockRep_word,h]
      rfl
    subst x
    simpa only [h] using And.intro hr (And.intro hp he)

/-- Convert a forward right power to the exact inverse left action. -/
theorem right_power_action (x:Normalized)(j:ℕ):
    ((longCycle^j)⁻¹ • x:Normalized).val=normalize (x.val*longCycle^j):=by
  change normalize (x.val*((longCycle^j)⁻¹)⁻¹)=_
  rw [inv_inv]

/-- Membership in a certified block entails membership in the
actual original long-cycle orbit of its true representative. -/
theorem word_mem_block_orbit (x:Normalized)(b:Block)(h:wordOf x.val∈b.val):
    orbitOf 6 x=orbitOf 6 (blockRep b):=by
  have H:=decide_eq_true_eq.mp (List.all_eq_true.mp blocks_iterates b.val b.property)
  rw [←H] at h
  obtain ⟨j,hj,he⟩:=List.mem_iterate.mp h
  have HX:x=(longCycle^j)⁻¹ • blockRep b:=by
    apply Subtype.ext
    apply wordOf_injective
    rw [right_power_action,wordOf_actual_iterate,blockRep_word]
    exact he
  symm
  apply orbit_eq.mpr
  refine ⟨j,?_⟩
  change longCycle^j • x=blockRep b
  rw [HX,smul_smul,mul_inv_cancel,one_smul]

/-- Reduce any inverse of a full-cycle power to a forward power
with exponent at most six. -/
theorem inverse_cycle_power (j:ℕ):
    (longCycle^j)⁻¹=longCycle^(6-j%6):=by
  have H6:longCycle^6=1:=Kly.full_period (by decide)
  have Hj:longCycle^j=longCycle^(j%6):=by
    conv_lhs => rw [←Nat.mod_add_div j 6,pow_add,pow_mul,H6,one_pow,mul_one]
  rw [Hj]
  apply inv_eq_of_mul_eq_one_right
  rw [←pow_add,Nat.add_sub_of_le (Nat.mod_lt _ (by decide:0<6)).le,H6]

/-- Conversely, an actual orbit element belongs to its unique
checked block. Uses the actual full-cycle order, not a
finite-iteration truncation assumption. -/
theorem orbit_word_mem_block (x:Normalized)(b:Block)
    (h:orbitOf 6 x=orbitOf 6 (blockRep b)):wordOf x.val∈b.val:=by
  obtain ⟨j,hj⟩:=orbit_eq.mp h
  change longCycle^j • blockRep b=x at hj
  have HE:x.val=normalize ((blockRep b).val*longCycle^(6-j%6)):=by
    rw [←hj]
    change normalize ((blockRep b).val*(longCycle^j)⁻¹)=_
    rw [inverse_cycle_power]
  rw [HE,wordOf_actual_iterate,blockRep_word]
  have H:=List.all_eq_true.mp blocks_closed_six b.val b.property
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp H) (6-j%6) (List.mem_range.mpr (by omega)))

/-- Exact block/actual orbit equivalence. The finite enumeration
is not a supplied set of orbit representatives. -/
noncomputable def blockOrbitEquiv:Block≃Orbit 6 Normalized:=
  Equiv.ofBijective (fun b=>orbitOf 6 (blockRep b)) (by
    constructor
    · intro a b he
      by_contra h
      have HD:List.Disjoint a.val b.val:=
        (List.nodup_flatten.mp blocks_flatten_nodup).2.forall a.property b.property
          (fun z=>h (Subtype.ext z))
      exact HD (block_head_mem a) (by
        have HM:=orbit_word_mem_block (blockRep a) b he
        rwa [blockRep_word] at HM)
    · intro o
      have HW:wordOf o.out.val∈words:=wordOf_normalized_mem _ o.out.property
      obtain ⟨b,hb,hx⟩:=List.mem_flatten.mp (blocks_partition.mem_iff.mpr HW)
      refine ⟨⟨b,hb⟩,?_⟩
      have H:=word_mem_block_orbit o.out ⟨b,hb⟩ hx
      exact H.symm.trans (orbit_out o))

theorem actual_block_orbit_len (b:Block):
    len (blockOrbitEquiv b)=b.val.length:=by
  change len (orbitOf 6 (blockRep b))=b.val.length
  rw [len_at]
  have HR:=blockRep_returns b
  have Hret:((longCycle^b.val.length)⁻¹ • blockRep b:Normalized)=blockRep b:=
    Subtype.ext ((right_power_action _ _).trans HR.1)
  have Hpos:0<MulAction.period longCycle (blockRep b):=by
    have H:=len_pos (n:=6) (by decide) (orbitOf 6 (blockRep b))
    rwa [len_at] at H
  have Hposb:0<b.val.length:=List.length_pos_iff.mpr (block_nonempty b)
  have HC:longCycle^b.val.length • blockRep b=blockRep b:=by
    calc
      _=longCycle^b.val.length • ((longCycle^b.val.length)⁻¹ • blockRep b):=by rw [Hret]
      _=_:=smul_inv_smul _ _
  have HD:MulAction.period longCycle (blockRep b)∣b.val.length:=
    MulAction.pow_smul_eq_iff_period_dvd.mp HC
  apply le_antisymm (Nat.le_of_dvd Hposb HD)
  by_contra! HH
  have HE:((longCycle^(MulAction.period longCycle (blockRep b)))⁻¹ • blockRep b:Normalized)=blockRep b:=by
    calc
      _=(longCycle^(MulAction.period longCycle (blockRep b)))⁻¹ •
        (longCycle^(MulAction.period longCycle (blockRep b)) • blockRep b):=by rw [MulAction.pow_period_smul]
      _=_:=inv_smul_smul _ _
  exact HR.2.1 _ Hpos HH ((right_power_action _ _).symm.trans (congrArg Subtype.val HE))

/-- True returned exponent at the actual orbit length. -/
theorem actual_block_orbit_return (b:Block):
    (normalizeExponent ((blockRep b).val*longCycle^(len (blockOrbitEquiv b)))).val=returnPhase b.val:=by
  rw [actual_block_orbit_len]
  exact (blockRep_returns b).2.2

end DotLie39.SmithFaithfulSix
