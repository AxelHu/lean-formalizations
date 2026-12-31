import DotLie39.SmithFaithfulSixCosets

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Dynkin
open scoped Classical

/-- Actual one-line notation using the six zero-based letters. -/
def letterValue (g:Sn 6)(i:Fin 6):ℕ:=(letterSix.symm (g (letterSix i))).val
def wordOf (g:Sn 6):List ℕ:=List.ofFn (letterValue g)

theorem letterValue_injective (g:Sn 6):Function.Injective (letterValue g):=by
  intro i j h
  apply letterSix.injective
  apply g.injective
  apply letterSix.symm.injective
  exact Fin.ext h

theorem wordOf_injective:Function.Injective wordOf:=by
  intro g h he
  have H:=List.ofFn_inj.mp he
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩:=letterSix.surjective x
  apply letterSix.symm.injective
  apply Fin.ext
  exact congrFun H i

theorem wordOf_perm (g:Sn 6):(wordOf g).Perm (List.range 6):=by
  apply (List.perm_ext_iff_of_nodup
    (List.nodup_ofFn.mpr (letterValue_injective g)) List.nodup_range).mpr
  intro a
  rw [List.mem_ofFn,List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (letterSix.symm (g (letterSix i))).isLt
  · intro ha
    let j:Fin 6:=⟨a,ha⟩
    refine ⟨letterSix.symm (g.symm (letterSix j)),?_⟩
    simp [letterValue,j]

theorem wordOf_normalized_mem (g:Sn 6)(hg:g firstLetter=firstLetter):
    wordOf g∈words:=by
  have HE:letterValue g 0=0:=by change (letterSix.symm (g firstLetter)).val=0;rw [hg];rfl
  have H:=wordOf_perm g
  unfold wordOf at H ⊢
  rw [List.ofFn_succ,HE] at H ⊢
  have HR:List.range 6=0::List.range' 1 5:=by decide
  rw [HR] at H
  exact List.mem_map.mpr ⟨_,List.mem_permutations.mpr H.cons_inv,rfl⟩

theorem wordOf_normalize_mem (g:Sn 6):wordOf (normalize g)∈words:=
  wordOf_normalized_mem _ (normalize_first g)

/-- Every certificate word corresponds to an actual Dynkin
permutation fixing the first letter, not just a formal array. -/
theorem actual_normalized_of_word (w:List ℕ)(hw:w∈words):
    ∃g:Sn 6,g firstLetter=firstLetter ∧ wordOf g=w:=by
  obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hw
  have HP:l.Perm (List.range' 1 5):=List.mem_permutations.mp hl
  have HW:(0::l).Perm (List.range 6):=by
    rw [show List.range 6=0::List.range' 1 5 by decide]
    exact HP.cons _
  have Hlen:(0::l).length=6:=by simpa using HW.length_eq
  have Hnodup:(0::l).Nodup:=HW.nodup_iff.mpr List.nodup_range
  let f:Fin 6→Fin 6:=fun i=>⟨(0::l)[i.val]'(by rw [Hlen];exact i.isLt),
    List.mem_range.mp (HW.mem_iff.mp (List.getElem_mem _))⟩
  have HF:Function.Injective f:=by
    intro i j h
    apply Fin.ext
    exact List.Nodup.getElem_inj Hnodup |>.mp (congrArg Fin.val h)
  let e:Equiv.Perm (Fin 6):=Equiv.ofBijective f ⟨HF,Finite.surjective_of_injective HF⟩
  let g:Sn 6:=letterSix.symm.trans (e.trans letterSix)
  refine ⟨g,?_,?_⟩
  · apply letterSix.symm.injective
    apply Fin.ext
    change (letterSix.symm (g firstLetter)).val=0
    have E:(letterSix.symm (g firstLetter))=f 0:=by simp [g,firstLetter,e]; rfl
    rw [E]
    rfl
  · unfold wordOf
    apply List.ext_getElem
    · simp [Hlen]
    · intro i hi hj
      rw [List.getElem_ofFn]
      have E:∀j:Fin 6,letterValue g j=(f j).val:=by intro j;simp [letterValue,g,e]; rfl
      rw [E]

theorem wordOf_cycle (g:Sn 6):
    wordOf (g*longCycle)=rawCycle (wordOf g):=by
  let f:=letterValue g
  have HE:∀i:Fin 6,letterValue (g*longCycle) i=f ⟨(i.val+5)%6,by omega⟩:=by
    intro i
    have H:=longCycle_pow_letter 1 i
    have H':(letterSix.symm (longCycle (letterSix i))).val=(i.val+5)%6:=by simpa using H
    have HH:longCycle (letterSix i)=letterSix ⟨(i.val+5)%6,by omega⟩:=by
      apply letterSix.symm.injective
      apply Fin.ext
      simpa using H'
    change (letterSix.symm (g (longCycle (letterSix i)))).val=_
    rw [HH]
    rfl
  unfold wordOf rawCycle
  rw [List.ofFn_succ' f]
  simp only [List.concat_eq_append,List.getLast?_concat,List.dropLast_concat,Option.getD_some]
  rw [List.ofFn_succ]
  congr 1

theorem wordOf_cycle_phase (g:Sn 6):
    (normalizeExponent (g*longCycle)).val=phase (wordOf g):=by
  unfold phase wordOf
  rw [List.ofFn_succ' (letterValue g),List.concat_eq_append,List.getLast?_concat,Option.getD_some]
  change (letterSix.symm (g (longCycle firstLetter))).val=_
  have H:longCycle firstLetter=letterSix 5:=by decide
  rw [H]
  rfl

theorem wordOf_normalize (g:Sn 6):
    wordOf (normalize g)=(wordOf g).map (fun x=>(x+6-(normalizeExponent g).val)%6):=by
  unfold wordOf
  rw [List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  change (letterSix.symm ((longCycle^(normalizeExponent g).val) (g (letterSix i)))).val=_
  have H:=longCycle_pow_letter (normalizeExponent g) (letterSix.symm (g (letterSix i)))
  simpa [letterValue] using H

/-- The concrete successor used in the census is EXACTLY the
original Dynkin right long-cycle action followed by normalization. -/
theorem wordOf_actual_step (g:Sn 6):
    wordOf (normalize (g*longCycle))=step (wordOf g):=by
  rw [wordOf_normalize,wordOf_cycle,wordOf_cycle_phase]
  rfl

end DotLie39.SmithFaithfulSix
