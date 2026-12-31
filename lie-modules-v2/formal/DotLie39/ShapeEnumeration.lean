import CommutingLifts.LieVerticesLabelsRows

namespace DotLie39
open CommutingLifts.LieVertices

/-- Positive compositions with a length budget. The first coordinate
is enumerated only up to the remaining total; no arbitrary list bound. -/
def rowsCompositions : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | fuel+1, n =>
      if n = 0 then [[]]
      else (List.range n).flatMap fun a =>
        (rowsCompositions fuel (n-(a+1))).map fun l => (a+1)::l

theorem positive_rows_length_le_sum (l:List ℕ)(h:∀ a∈l,0<a) : l.length≤l.sum:=by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1:0<a:=h a (by simp)
    have h2:∀ b∈l,0<b:=fun b hb=>h b (by simp [hb])
    simp only [List.length_cons,List.sum_cons]
    have H:=ih h2
    omega

/-- Exhaustiveness follows by induction on the length budget and
the actual positive head; all bounded positive lists are covered. -/
theorem rowsCompositions_complete (fuel n:ℕ)(l:List ℕ)
    (hlen:l.length≤fuel)(hsum:l.sum=n)(hpos:∀a∈l,0<a):
    l∈rowsCompositions fuel n:=by
  induction fuel generalizing n l with
  | zero =>
    have H:l=[]:=List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst l
    simp at hsum
    subst n
    simp [rowsCompositions]
  | succ fuel ih =>
    cases l with
    | nil =>
      simp at hsum
      subst n
      simp [rowsCompositions]
    | cons a l =>
      have ha:0<a:=hpos a (by simp)
      have ht:∀b∈l,0<b:=fun b hb=>hpos b (by simp [hb])
      have hlen':l.length≤fuel:=by simpa using hlen
      simp only [List.sum_cons] at hsum
      have hn:n≠0:=by omega
      have hsum':l.sum=n-((a-1)+1):=by omega
      simp only [rowsCompositions,hn,ite_false]
      apply List.mem_flatMap.mpr
      refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_map.mpr
      exact ⟨l,ih _ _ hlen' hsum' ht,by congr 1;omega⟩

/-- Filter positive compositions by decreasing order and the actual
multiplicity bound, with executable list predicates. -/
def regularRowEnumeration (n p:ℕ):List (List ℕ):=
  (rowsCompositions n n).filter (fun l =>
    decide (l.Pairwise (· ≥ ·)) && l.all (fun a=>decide (l.count a<p)))

theorem actual_rows_positive {n p:ℕ}(u:Labels.Shapes n p):
    ∀a∈Labels.rows u,0<a:=by
  intro a ha
  apply u.val.parts_pos
  rw [←Labels.parts u]
  exact ha

theorem actual_rows_count_lt {n p:ℕ}(u:Labels.Shapes n p):
    ∀a∈Labels.rows u,(Labels.rows u).count a<p:=by
  intro a ha
  rw [←Multiset.coe_count,Labels.parts]
  exact (Finset.mem_filter.mp u.property).2 a (by rw [←Labels.parts]; exact ha)

/-- Actual p-regular partition labels necessarily lie in the
finite executable enumeration, from the original label API. -/
theorem actual_rows_enumeration_complete {n p:ℕ}(u:Labels.Shapes n p):
    Labels.rows u∈regularRowEnumeration n p:=by
  have Hpos:=actual_rows_positive u
  have Hlen:=positive_rows_length_le_sum _ Hpos
  rw [Labels.rows_sum] at Hlen
  apply List.mem_filter.mpr
  refine ⟨rowsCompositions_complete n n _ Hlen (Labels.rows_sum u) Hpos,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨List.sortedGE_iff_pairwise.mp (Labels.rows_sorted u),?_⟩
  apply List.all_eq_true.mpr
  intro a ha
  exact decide_eq_true (actual_rows_count_lt u a ha)

/-- Required six rows for actual degree 8 characteristic 2. -/
theorem rows_eight_two (u:Labels.Shapes 8 2):
    Labels.rows u∈([[8],[7,1],[6,2],[5,3],[5,2,1],[4,3,1]]:List (List ℕ)):=by
  have H:=actual_rows_enumeration_complete u
  have E:regularRowEnumeration 8 2=
      ([[4,3,1],[5,2,1],[5,3],[6,2],[7,1],[8]]:List (List ℕ)):=by decide
  rw [E] at H
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at H ⊢
  tauto

/-- The recursive generator produces only positive lists of the
specified sum, so coverage is not just one-sided. -/
theorem rowsCompositions_sound (fuel n:ℕ)(l:List ℕ)
    (h:l∈rowsCompositions fuel n):
    l.sum=n ∧ (∀a∈l,0<a):=by
  induction fuel generalizing n l with
  | zero =>
    by_cases hn:n=0
    · subst n
      simp [rowsCompositions] at h
      subst l
      simp
    · simp [rowsCompositions,hn] at h
  | succ fuel ih =>
    by_cases hn:n=0
    · subst n
      simp [rowsCompositions] at h
      subst l
      simp
    · simp only [rowsCompositions,hn,ite_false] at h
      obtain ⟨a,ha,hl⟩:=List.mem_flatMap.mp h
      obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hl
      obtain ⟨hs,hp⟩:=ih _ _ ht
      have han:a<n:=List.mem_range.mp ha
      constructor
      · simp only [List.sum_cons,hs]
        omega
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl|hb
        · omega
        · exact hp b hb

/-- Construct a true original partition label from its rows.
Sortedness and multiplicity ensure that reading the rows back
returns exactly the same list. -/
theorem actual_shape_of_rows {n p:ℕ}(l:List ℕ)(hs:l.sum=n)
    (hpos:∀a∈l,0<a)(hsort:l.Pairwise (· ≥ ·))
    (hcount:∀a∈l,l.count a<p):
    ∃u:Labels.Shapes n p,Labels.rows u=l:=by
  classical
  let part:Nat.Partition n:=
    ⟨(l:Multiset ℕ),fun {i} hi=>hpos i hi,by exact hs⟩
  have hpart:part∈Nat.Partition.countRestricted n p:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro a ha
    change Multiset.count a (l:Multiset ℕ)<p
    rw [Multiset.coe_count]
    exact hcount a ha
  let u:Labels.Shapes n p:=⟨part,hpart⟩
  refine ⟨u,?_⟩
  apply List.Perm.eq_of_pairwise' (List.sortedGE_iff_pairwise.mp (Labels.rows_sorted u)) hsort
  apply Multiset.coe_eq_coe.mp
  rw [Labels.parts]

theorem actual_rows_enumeration_sound {n p:ℕ}(l:List ℕ)
    (h:l∈regularRowEnumeration n p):
    ∃u:Labels.Shapes n p,Labels.rows u=l:=by
  obtain ⟨hc,hf⟩:=List.mem_filter.mp h
  obtain ⟨hs,hp⟩:=rowsCompositions_sound n n l hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hf
  apply actual_shape_of_rows l hs hp hf.1
  intro a ha
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp hf.2) a ha)

/-- All rows of the executable list are realized by exactly one
actual p-regular label, not merely a candidate partition. -/
theorem actual_rows_enumeration_iff_unique {n p:ℕ}(l:List ℕ):
    l∈regularRowEnumeration n p↔∃!u:Labels.Shapes n p,Labels.rows u=l:=by
  constructor
  · intro h
    obtain ⟨u,hu⟩:=actual_rows_enumeration_sound l h
    exact ⟨u,hu,fun v hv=>Labels.rows_injective (hv.trans hu.symm)⟩
  · rintro ⟨u,hu,_⟩
    rw [←hu]
    exact actual_rows_enumeration_complete u

/-- The source label type and the enumerated row subtype are
equivalent. This is a genuine label identification by rows. -/
noncomputable def actualRowsEquiv (n p:ℕ):
    Labels.Shapes n p ≃ {l:List ℕ//l∈regularRowEnumeration n p}:=
  Equiv.ofBijective (fun u=>⟨Labels.rows u,actual_rows_enumeration_complete u⟩)
    ⟨fun u v h=>Labels.rows_injective (congrArg Subtype.val h),
     fun l=>by obtain ⟨u,hu⟩:=actual_rows_enumeration_sound l.val l.property
               exact ⟨u,Subtype.ext hu⟩⟩

/-- An actual list of the original labels, in enumeration order. -/
noncomputable def actualLabelEnumeration (n p:ℕ):List (Labels.Shapes n p):=
  (regularRowEnumeration n p).attach.map (actualRowsEquiv n p).symm

theorem actualLabelEnumeration_complete {n p:ℕ}(u:Labels.Shapes n p):
    u∈actualLabelEnumeration n p:=by
  unfold actualLabelEnumeration
  exact List.mem_map.mpr ⟨actualRowsEquiv n p u,List.mem_attach _ _,(actualRowsEquiv n p).symm_apply_apply u⟩

theorem actualLabelEnumeration_nodup {n p:ℕ}
    (h:(regularRowEnumeration n p).Nodup):
    (actualLabelEnumeration n p).Nodup:=
  h.attach.map (actualRowsEquiv n p).symm.injective

theorem actualLabelEnumeration_length (n p:ℕ):
    (actualLabelEnumeration n p).length=(regularRowEnumeration n p).length:=by
  simp [actualLabelEnumeration]

/-- Six actual row types in degree 5 characteristic 5. -/
theorem rows_five_five (u:Labels.Shapes 5 5):
    Labels.rows u∈([[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1]]:List (List ℕ)):=by
  have H:=actual_rows_enumeration_complete u
  have E:regularRowEnumeration 5 5=
      ([[2,1,1,1],[2,2,1],[3,1,1],[3,2],[4,1],[5]]:List (List ℕ)):=by decide
  rw [E] at H
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at H ⊢
  tauto

/-- Sixteen actual row types in degree 9 characteristic 3. -/
theorem rows_nine_three (u:Labels.Shapes 9 3):
    Labels.rows u∈([[9],[8,1],[7,2],[7,1,1],[6,3],[6,2,1],
      [5,4],[5,3,1],[5,2,2],[5,2,1,1],[4,4,1],[4,3,2],
      [4,3,1,1],[4,2,2,1],[3,3,2,1],[3,2,2,1,1]]:List (List ℕ)):=by
  have H:=actual_rows_enumeration_complete u
  have E:regularRowEnumeration 9 3=
    ([[3,2,2,1,1],[3,3,2,1],[4,2,2,1],[4,3,1,1],[4,3,2],[4,4,1],
      [5,2,1,1],[5,2,2],[5,3,1],[5,4],[6,2,1],[6,3],[7,1,1],[7,2],[8,1],[9]]:List (List ℕ)):=by decide
  rw [E] at H
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at H ⊢
  tauto

theorem eight_labels_nodup:(actualLabelEnumeration 8 2).Nodup:=
  actualLabelEnumeration_nodup (by decide)

theorem five_labels_nodup:(actualLabelEnumeration 5 5).Nodup:=
  actualLabelEnumeration_nodup (by decide)

theorem nine_labels_nodup:(actualLabelEnumeration 9 3).Nodup:=
  actualLabelEnumeration_nodup (by decide)

theorem eight_labels_length:(actualLabelEnumeration 8 2).length=6:=
  (actualLabelEnumeration_length 8 2).trans (by decide)

theorem five_labels_length:(actualLabelEnumeration 5 5).length=6:=
  (actualLabelEnumeration_length 5 5).trans (by decide)

theorem nine_labels_length:(actualLabelEnumeration 9 3).length=16:=
  (actualLabelEnumeration_length 9 3).trans (by decide)

end DotLie39
