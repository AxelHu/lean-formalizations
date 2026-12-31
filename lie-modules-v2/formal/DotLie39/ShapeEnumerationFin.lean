import DotLie39.ShapeEnumeration

namespace DotLie39
open CommutingLifts.LieVertices

/-- Reading the actual label list returns exactly the executable
rows, not merely a permutation or a subset. -/
theorem actualLabelEnumeration_rows (n p:ℕ):
    (actualLabelEnumeration n p).map Labels.rows=regularRowEnumeration n p:=by
  unfold actualLabelEnumeration
  rw [List.map_map]
  have HE:∀l:{l:List ℕ//l∈regularRowEnumeration n p},
      Labels.rows ((actualRowsEquiv n p).symm l)=l.val:=by
    intro l
    exact congrArg Subtype.val ((actualRowsEquiv n p).apply_symm_apply l)
  calc
    _=(regularRowEnumeration n p).attach.map (fun i=>i.val):=
      List.map_congr_left (fun l _=>HE l)
    _=_:=by
      rw [show (fun i:{l:List ℕ//l∈regularRowEnumeration n p}=>i.val)=(fun i=>id i.val) from rfl]
      rw [List.attach_map_val,List.map_id]

/-- Finite enumeration of the original label type, directly
usable by Fintype.sum_equiv without any supplied label table. -/
noncomputable def actualLabelFinEquiv (n p:ℕ)
    (h:(actualLabelEnumeration n p).Nodup):
    Fin (actualLabelEnumeration n p).length≃Labels.Shapes n p:=
  Equiv.ofBijective (actualLabelEnumeration n p).get
    ⟨List.nodup_iff_injective_get.mp h,fun u=>List.mem_iff_get.mp (actualLabelEnumeration_complete u)⟩

noncomputable def eightLabelFinEquiv:Fin 6≃Labels.Shapes 8 2:=
  (finCongr eight_labels_length.symm).trans (actualLabelFinEquiv 8 2 eight_labels_nodup)

noncomputable def fiveLabelFinEquiv:Fin 6≃Labels.Shapes 5 5:=
  (finCongr five_labels_length.symm).trans (actualLabelFinEquiv 5 5 five_labels_nodup)

noncomputable def nineLabelFinEquiv:Fin 16≃Labels.Shapes 9 3:=
  (finCongr nine_labels_length.symm).trans (actualLabelFinEquiv 9 3 nine_labels_nodup)

theorem eight_label_card:Fintype.card (Labels.Shapes 8 2)=6:=by
  rw [←Fintype.card_congr eightLabelFinEquiv,Fintype.card_fin]

theorem five_label_card:Fintype.card (Labels.Shapes 5 5)=6:=by
  rw [←Fintype.card_congr fiveLabelFinEquiv,Fintype.card_fin]

theorem nine_label_card:Fintype.card (Labels.Shapes 9 3)=16:=by
  rw [←Fintype.card_congr nineLabelFinEquiv,Fintype.card_fin]

end DotLie39
