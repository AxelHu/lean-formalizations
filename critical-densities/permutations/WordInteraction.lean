import RowPerturbation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! ### OrderLog -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! Scalar logarithm comparison on the narrow cones. -/

open Real

lemma log_span {X Y L U : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hl : L*Y ≤ Y-X) (hu : Y-X ≤ U*X) :
    L ≤ log Y-log X ∧ log Y-log X ≤ U := by
  rw [← log_div hy.ne' hx.ne']
  have h := div_pos hy hx
  constructor
  · apply le_trans _ (one_sub_inv_le_log_of_pos h)
    rw [inv_div, le_sub_comm, div_le_iff₀ hy]
    linarith
  · apply (log_le_sub_one_of_pos h).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hx]
    linarith

def ratio (A B C : ℝ) := 1+A*B/(M*C)

lemma scale (A B C : ℝ) (hc : 1 ≤ C) :
    ratio A B C * (M*C) = M*C+A*B := by
  have hp : 0 < M*C := mul_pos (by norm_num [M]) (by linarith)
  unfold ratio
  rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']

lemma scale_bounds {A B C D : ℝ}
    (ha : 5 ≤ A ∧ A ≤ 5.0005) (hb : 1 ≤ B ∧ B ≤ 1.00007)
    (hc : 1 ≤ C ∧ C ≤ 1.00000001) (hd : 1 ≤ D ∧ D ≤ 1.00000001) :
    M ≤ (M*C+A*B)*D ∧ (M*C+A*B)*D ≤ 1.00001*M := by
  have hm : 0 ≤ M := by norm_num [M]
  have he : M ≤ M*C+A*B :=
    (le_mul_of_one_le_right hm hc.1).trans
      (le_add_of_nonneg_right (mul_nonneg (by linarith [ha.1]) (by linarith [hb.1])))
  have hu := mul_le_mul ha.2 hb.2 (by linarith [hb.1]) (by norm_num)
  have hv := mul_le_mul_of_nonneg_left hc.2 hm
  have hw := mul_le_mul_of_nonneg_left hd.2 (hm.trans he)
  unfold M at *
  constructor
  · exact he.trans (le_mul_of_one_le_right (hm.trans he) hd.1)
  · linarith

lemma numerator {A B C u v : ℝ}
    (ha : 5 ≤ A ∧ A ≤ 5.0005) (hb : 1 ≤ B ∧ B ≤ 1.00007)
    (hc : 1 ≤ C ∧ C ≤ 1.00000001)
    (hu : 0 ≤ u) (hv : 0 ≤ v ∧ v ≤ u/150000) :
    0.99996*u ≤ B*(u*C-A*v) ∧ B*(u*C-A*v) ≤ 1.00009*u := by
  have h1 := le_mul_of_one_le_right hu hc.1
  have h2 := mul_le_mul_of_nonneg_left hc.2 hu
  have h3 := mul_le_mul ha.2 hv.2 hv.1 (by norm_num)
  have h4 := mul_nonneg (show 0 ≤ A by linarith [ha.1]) hv.1
  have h5 : 0 ≤ u*C-A*v := by linarith
  have h6 := le_mul_of_one_le_left h5 hb.1
  have h7 := mul_le_mul_of_nonneg_right hb.2 h5
  constructor <;> linarith

theorem log_span_cone {A B C A' C' : ℝ} (ha : 5 ≤ A ∧ A ≤ 5.0005)
    (ha' : 5 ≤ A' ∧ A' ≤ 5.0005) (hb : 1 ≤ B ∧ B ≤ 1.00007)
    (hc : 1 ≤ C ∧ C ≤ 1.00000001) (hc' : 1 ≤ C' ∧ C' ≤ 1.00000001)
    (hu : 0 ≤ A'-A) (hv : 0 ≤ C'-C ∧ C'-C ≤ (A'-A)/150000) :
    0.9999/M*(A'-A) ≤ log (ratio A' B C')-log (ratio A B C) ∧
    log (ratio A' B C')-log (ratio A B C) ≤ 1.0001/M*(A'-A) := by
  have hM : 0 < M := by norm_num [M]
  have H : 0 < M*C*C' := mul_pos (mul_pos hM (by linarith [hc.1])) (by linarith [hc'.1])
  have hx : ratio A B C * (M*C*C') = (M*C+A*B)*C' := by
    rw [← mul_assoc,scale _ _ _ hc.1]
  have hy : ratio A' B C' * (M*C*C') = (M*C'+A'*B)*C := by
    rw [mul_right_comm M,← mul_assoc,scale _ _ _ hc'.1]
  obtain ⟨h1,_⟩ := scale_bounds ha hb hc hc'
  obtain ⟨h2,h3⟩ := scale_bounds ha' hb hc' hc
  have hx0 := pos_of_mul_pos_left (hx.symm ▸ hM.trans_le h1 :
    0 < ratio A B C * (M*C*C')) H.le
  have hy0 := pos_of_mul_pos_left (hy.symm ▸ hM.trans_le h2 :
    0 < ratio A' B C' * (M*C*C')) H.le
  obtain ⟨hl,hh⟩ := numerator ha hb hc hu hv
  apply log_span hx0 hy0
  · apply le_of_mul_le_mul_right _ H
    rw [mul_assoc,sub_mul,hx,hy]
    have hu' := mul_le_mul_of_nonneg_left h3 hu
    unfold M at *
    linarith
  · apply le_of_mul_le_mul_right _ H
    rw [sub_mul,mul_assoc _ (ratio A B C),hx,hy]
    have hl' := mul_le_mul_of_nonneg_left h1 hu
    unfold M at *
    linarith

end PermutationGap
end

/-! ### OrderColumn -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! The normalized column law need only be supported in this box. -/

open Real

structure Column where
  x : ℝ
  y : ℝ
  xbound : 0 ≤ x ∧ x ≤ 1/150000
  ybound : 0 ≤ y ∧ y ≤ 1/150000

def A (P : Row) := 5+P.x+P.y
def B (Y : Column) := 1+5*Y.x+5*Y.y
def C (P : Row) (Y : Column) := 1+a*P.x*Y.x+b*P.y*Y.y

lemma A_range (P : Row) : 5 ≤ A P ∧ A P ≤ 5.0005 := by
  unfold A
  constructor <;> linarith [P.x0,P.y0,P.bound]

lemma B_range (Y : Column) : 1 ≤ B Y ∧ B Y ≤ 1.00007 := by
  unfold B
  obtain ⟨hx,hx'⟩ := Y.xbound
  obtain ⟨hy,hy'⟩ := Y.ybound
  constructor <;> linarith

lemma coeff {c y : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1/150000) :
    0 ≤ c*y ∧ c*y ≤ 1/150000 :=
  ⟨mul_nonneg hc hy.1, (mul_le_of_le_one_left hy.1 hc').trans hy.2⟩

lemma C_diff {P Q : Row} (hx : 0 ≤ Q.x-P.x) (hy : 0 ≤ Q.y-P.y) (Y : Column) :
    0 ≤ C Q Y-C P Y ∧ C Q Y-C P Y ≤ (A Q-A P)/150000 := by
  obtain ⟨ha,ha'⟩ := coeff (by norm_num [a] : 0 ≤ a) (by norm_num [a]) Y.xbound
  obtain ⟨hb,hb'⟩ := coeff (by norm_num [b] : 0 ≤ b) (by norm_num [b]) Y.ybound
  unfold C A
  constructor
  · linarith [mul_nonneg ha hx,mul_nonneg hb hy]
  · linarith [mul_le_mul_of_nonneg_right ha' hx,mul_le_mul_of_nonneg_right hb' hy]

lemma C_range (P : Row) (Y : Column) :
    1 ≤ C P Y ∧ C P Y ≤ 1.00000001 := by
  have hx : 0 ≤ P.x-zero.x := by simpa [zero] using P.x0
  have hy : 0 ≤ P.y-zero.y := by simpa [zero] using P.y0
  obtain ⟨hl,hh⟩ := C_diff hx hy Y
  have c0 : C zero Y = 1 := by simp [C,zero]
  have a0 : A zero = 5 := by simp [A,zero]
  constructor <;> linarith [(A_range P).2]

def reading (P : Row) (Y : Column) := log (ratio (A P) (B Y) (C P Y))

theorem reading_response (Y : Column) (P Q : Row) (hx : 0 ≤ Q.x-P.x) (hy : 0 ≤ Q.y-P.y) :
    0.9999/M*(Q.x-P.x+(Q.y-P.y)) ≤ reading Q Y-reading P Y ∧
    reading Q Y-reading P Y ≤ 1.0001/M*(Q.x-P.x+(Q.y-P.y)) := by
  have hid : A Q-A P = Q.x-P.x+(Q.y-P.y) := by unfold A; ring
  have H := log_span_cone (A_range P) (A_range Q) (B_range Y) (C_range P Y) (C_range Q Y)
    (by rw [hid]; exact add_nonneg hx hy) (C_diff hx hy Y)
  rw [hid] at H
  exact H

def columnStep (c x e : ℝ) := (c*x+e)/(1+5*e)

lemma column_bound {c x e : ℝ}
    (hc : 0 ≤ c ∧ c ≤ 5/6) (hx : 0 ≤ x ∧ x ≤ 1/150000)
    (he : 0 ≤ e ∧ e ≤ 1.00007/M) :
    0 ≤ columnStep c x e ∧ columnStep c x e ≤ 1/150000 := by
  have hs : 0 < 1+5*e := by linarith [he.1]
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hc.1 hx.1) he.1) hs.le,
    (div_le_iff₀ hs).mpr ?_⟩
  unfold M at he
  linarith [mul_le_mul hc.2 hx.2 hx.1 (by norm_num),he.1,he.2]

def stepColumn (Y : Column) (i : Bool) : Column :=
  let e := if i then B Y/M else 0
  have he : 0 ≤ e ∧ e ≤ 1.00007/M := by
    dsimp only [e]
    cases i
    · norm_num [M]
    · simp only [if_true]
      have hp : 0 < M := by norm_num [M]
      exact ⟨div_nonneg (by linarith [(B_range Y).1]) hp.le,
        div_le_div_of_nonneg_right (B_range Y).2 hp.le⟩
  ⟨columnStep a Y.x e, columnStep b Y.y e,
    column_bound (by norm_num [a]) Y.xbound he, column_bound (by norm_num [b]) Y.ybound he⟩

end PermutationGap
end

/-! ### OrderMatrix -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! A word is multiplied from left to right. The constant scalar
per letter cancels from every comparison at fixed length. -/

open Real

abbrev Word := List Bool
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def letter (i : Bool) : Mat :=
  if i then !![1+5/M, 25/M, 25/M; 1/M, a+5/M, 5/M; 1/M, 5/M, b+5/M]
  else !![1,0,0; 0,a,0; 0,0,b]

def matrix (w : Word) : Mat := (w.map letter).prod

def value (P : Row) (w : Word) :=
  matrix w 0 0 + P.x * matrix w 1 0 + P.y * matrix w 2 0

def logEntry (w : Word) := log (matrix w 0 0)

lemma row_product (P : Row) (i : Bool) (w : Word) :
    value P (i::w) =
      (1+bump P i)*matrix w 0 0 +
      (a*P.x+5*bump P i)*matrix w 1 0 +
      (b*P.y+5*bump P i)*matrix w 2 0 := by
  have hh : matrix (i::w) = letter i * matrix w := by simp [matrix]
  unfold value
  rw [hh]
  cases i <;> simp [letter,Matrix.mul_apply,Fin.sum_univ_three,bump,off] <;> ring

lemma value_move (P : Row) (i : Bool) (w : Word) :
    value P (i::w) = (1+bump P i)*value (move P i) w := by
  rw [row_product]
  have hx : (move P i).x*(1+bump P i) = a*P.x+5*bump P i := by
    rw [move_x]; exact update_eq (bump_pos P i).1
  have hy : (move P i).y*(1+bump P i) = b*P.y+5*bump P i := by
    rw [move_y]; exact update_eq (bump_pos P i).1
  rw [← hx,← hy]
  unfold value
  ring

lemma value_pos (P : Row) (w : Word) : 0 < value P w := by
  induction w generalizing P with
  | nil => simp [value,matrix]
  | cons i w ih =>
    rw [value_move]
    exact mul_pos (by linarith [(bump_pos P i).1]) (ih _)

lemma entry_pos (w : Word) : 0 < matrix w 0 0 := by
  simpa [value,zero] using value_pos zero w

def baseColumn : Column :=
  ⟨0,0,by norm_num,by norm_num⟩

def col (w : Word) : Column :=
  w.foldr (fun i Y => stepColumn Y i) baseColumn

def colOff (Y : Column) (i : Bool) : ℝ := if i then B Y/M else 0

lemma col_x' (i : Bool) (Y : Column) :
    (stepColumn Y i).x = (a*Y.x+colOff Y i)/(1+5*colOff Y i) := rfl

lemma col_y' (i : Bool) (Y : Column) :
    (stepColumn Y i).y = (b*Y.y+colOff Y i)/(1+5*colOff Y i) := rfl

lemma colOff_nn (Y : Column) (i : Bool) : 0 ≤ colOff Y i := by
  cases i
  · exact le_rfl
  · exact div_nonneg (by linarith [(B_range Y).1]) (by norm_num [M])

lemma matrix_column (w : Word) :
    matrix w 1 0 = matrix w 0 0 * (col w).x ∧
    matrix w 2 0 = matrix w 0 0 * (col w).y := by
  induction w with
  | nil => simp [matrix,col,baseColumn]
  | cons i w ih =>
    have hm : matrix (i::w) = letter i * matrix w := by simp [matrix]
    have hc : col (i::w) = stepColumn (col w) i := rfl
    have hh : 1+5*colOff (col w) i ≠ 0 := by linarith [colOff_nn (col w) i]
    rw [hm,hc,col_x',col_y',← mul_div_assoc,← mul_div_assoc,eq_div_iff hh,eq_div_iff hh]
    cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_three,letter,ih.1,ih.2,colOff,B]
    all_goals (try constructor) <;> ring

end PermutationGap
end

/-! ### OrderDifference -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! A mixed difference for any fixed prefix, middle word and suffix.
The empty words and adjacent positions are included. -/

open Real

lemma value0 (P : Row) (v : Word) :
    value P (false::v) = matrix v 0 0*C P (col v) := by
  rw [row_product,(matrix_column v).1,(matrix_column v).2]
  simp only [bump,Bool.false_eq_true,if_false,C]
  ring

lemma value1 (P : Row) (v : Word) :
    value P (true::v) =
      (C P (col v)+A P*B (col v)/M)*matrix v 0 0 := by
  rw [row_product,(matrix_column v).1,(matrix_column v).2]
  simp only [bump,if_true,C,A,B,off]
  ring

lemma log_gap (P : Row) (v : Word) :
    log (value P (true::v))-log (value P (false::v)) = reading P (col v) := by
  have hm : 0 < M := by norm_num [M]
  have hc : 0 < C P (col v) := zero_lt_one.trans_le (C_range P (col v)).1
  have hx := entry_pos v
  rw [← log_div (value_pos _ _).ne' (value_pos _ _).ne',value0,value1]
  unfold reading ratio
  congr 1
  field_simp

def stroke (P : Row) (w : Word) := w.foldl move P

lemma prefix_gap (P : Row) (u v : Word) :
    log (value P (u++true::v))-log (value P (u++false::v)) =
      reading (stroke P u) (col v) := by
  induction u generalizing P with
  | nil => exact log_gap P v
  | cons i u ih =>
    have hn : 1+bump P i ≠ 0 := by linarith [(bump_pos P i).1]
    simp only [List.cons_append,value_move,log_mul hn (value_pos _ _).ne',
       add_sub_add_left_eq_sub]
    exact ih (move P i)

theorem flip (u v : Word) :
    logEntry (u++true::v) - logEntry (u++false::v) =
      reading (stroke zero u) (col v) := by
  simpa [logEntry,zero,value] using prefix_gap zero u v

def mixed (u w v : Word) :=
  (logEntry (u++true::(w++true::v))-logEntry (u++true::(w++false::v))) -
  (logEntry (u++false::(w++true::v))-logEntry (u++false::(w++false::v)))

lemma propagate_pair {j : ℕ} {P Q : Row} (h : PairBound j P Q) (w : Word) :
    PairBound (w.length+j) (stroke P w) (stroke Q w) := by
  induction w generalizing P Q j with
  | nil => simpa [stroke] using h
  | cons i w ih =>
    rw [List.length_cons,show w.length+1+j=w.length+(j+1) by omega]
    exact ih (h.push i)

theorem mixed_interval (u w v : Word) :
    lower w.length ≤ mixed u w v ∧ mixed u w v ≤ upper w.length := by
  have hf : ∀ i : Bool, logEntry (u++i::(w++true::v)) -
      logEntry (u++i::(w++false::v)) =
      reading (stroke (move (stroke zero u) i) w) (col v) := by
    intro i
    simpa only [List.append_assoc,List.cons_append,stroke,List.foldl_append,
      List.foldl_cons] using flip (u++i::w) v
  have hh : Responsive (fun P => reading P (col v)) := reading_response (col v)
  unfold mixed
  rw [hf,hf]
  exact (propagate_pair (starts (stroke zero u)) w).response hh

lemma row_unique {P Q : Row} (hx : P.x=Q.x) (hy : P.y=Q.y) : P=Q := by
  cases P
  cases Q
  congr

lemma col_unique {X Y : Column} (hx : X.x=Y.x) (hy : X.y=Y.y) : X=Y := by
  cases X
  cases Y
  congr

lemma empty_response (n m : ℕ) :
    logEntry (List.replicate n false++true::List.replicate m false) -
    logEntry (List.replicate n false++false::List.replicate m false) =
      log (1+5/M) := by
  have hz : move zero false = zero := by
    apply row_unique <;> simp [move_x,move_y,bump,update,zero]
  have hc : stepColumn baseColumn false = baseColumn := by
    apply col_unique <;> simp [col_x',col_y',colOff,baseColumn]
  have h1 : stroke zero (List.replicate n false) = zero := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change stroke (move zero false) _ = _
      rwa [hz]
  have h2 : col (List.replicate m false) = baseColumn := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ]
      change stepColumn (col (List.replicate m false)) false = _
      rwa [ih]
  rw [flip,h1,h2]
  simp [reading,ratio,zero,baseColumn,A,B,C]

end PermutationGap
end
