import DotLie39.SmithFaithfulSixAction

namespace DotLie39.SmithFaithfulSix
open CommutingLifts.LieVertices Dynkin
open scoped Classical

/-- The source index of a right prefix rotation of length k+2.
The first output is the last input of the prefix; the remaining
prefix coordinates shift right and the suffix stays in place. -/
def prefixSource (k : Fin 5) (i : Fin 6) : Fin 6 :=
  if i.val = 0 then ⟨k.val+1,by omega⟩
  else if i.val < k.val+2 then ⟨i.val-1,by omega⟩ else i

theorem actual_prefix_letter (k : Fin 5) (i : Fin 6) :
    cycle 6 (k.val+2) (letterSix i) = letterSix (prefixSource k i) := by
  fin_cases k <;> fin_cases i <;> decide

def rawPrefixWord (k : Fin 5) (w : List ℕ) : List ℕ :=
  List.ofFn (fun i : Fin 6 => w[(prefixSource k i).val]?.getD 0)

def prefixPhase (k : Fin 5) (w : List ℕ) : ℕ := w[k.val+1]?.getD 0

def prefixStep (k : Fin 5) (w : List ℕ) : List ℕ :=
  (rawPrefixWord k w).map (fun a => (a+6-prefixPhase k w)%6)

theorem wordOf_prefix (k : Fin 5) (g : Sn 6) :
    wordOf (g * cycle 6 (k.val+2)) = rawPrefixWord k (wordOf g) := by
  unfold wordOf rawPrefixWord
  apply List.ofFn_inj.mpr
  funext i
  rw [List.getElem?_ofFn]
  simp only [(prefixSource k i).isLt,dite_true,Option.getD_some]
  unfold letterValue
  change (letterSix.symm (g (cycle 6 (k.val+2) (letterSix i)))).val = _
  rw [actual_prefix_letter]

theorem wordOf_prefix_phase (k : Fin 5) (g : Sn 6) :
    (normalizeExponent (g * cycle 6 (k.val+2))).val = prefixPhase k (wordOf g) := by
  unfold normalizeExponent prefixPhase wordOf
  rw [List.getElem?_ofFn]
  have hk : k.val+1<6 := by omega
  simp only [hk,dite_true,Option.getD_some]
  change (letterSix.symm (g (cycle 6 (k.val+2) (letterSix 0)))).val = _
  rw [actual_prefix_letter]
  rfl

theorem actual_prefix_step (k : Fin 5) (x : Normalized) :
    wordOf (((cycle 6 (k.val+2))⁻¹ • x : Normalized).val) =
      prefixStep k (wordOf x.val) := by
  change wordOf (normalize (x.val * ((cycle 6 (k.val+2))⁻¹)⁻¹)) = _
  rw [inv_inv, wordOf_normalize, wordOf_prefix, wordOf_prefix_phase]
  rfl

end DotLie39.SmithFaithfulSix
