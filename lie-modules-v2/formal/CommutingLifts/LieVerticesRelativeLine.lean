module
public import CommutingLifts.LieVerticesRelativeRecovery

/-!
# The cut isomorphism on the actual top cycle equations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f : List P → A}
    {F : List P → P → List P → A}

variable {g : P → List P → A}

structure KernelRows (E H Y : P) (g : P → List P → A) : Prop where
  rows : Rows E H Y g
  cycles (l : P) : Cycle H Y (g l)
  sum (s : List P) : ∑ l, g l s = 0

theorem Cut.front_kernel (h : Cut E H) (hs : Sound E H Y F) (hf : Balanced E H F) :
    KernelRows E H Y (front F) := by
  have hg := h.front_rows hs
  refine ⟨hg,?_,h.augmentation hs hf⟩
  intro l
  refine ⟨fun _ hn => (hg hn).2,?_⟩
  intro a b
  by_cases hm : ∀ t, front F l (a ++ t :: b) = 0
  · exact sum_eq_zero (fun t _ => hm t)
  obtain ⟨t,ht⟩ := not_forall.mp hm
  have hc := hs ht
  exact hf.right [] l a b (by simp [Inside]) hc.rise.1
    (fun z hz => hc.interval (List.mem_append_left _ hz))
    (fun z hz => hc.interval (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))

theorem KernelRows.zero (hg : KernelRows E H Y g) (x : P) (a b : List P) :
    (∑ t, ∑ l, if l ≤ x then g l (a ++ t :: b) else 0) = 0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  by_cases hl : l ≤ x
  · simpa only [ite_eq_left hl] using (hg.cycles l).panel a b
  · simp [hl]

theorem Cut.across_balanced (h : Cut E H) (hg : KernelRows E H Y g) :
    Balanced E H (across E H g) := by
  constructor
  · intro a v b x c _ _ _ _ _
    simp only [across,List.length_append,List.length_cons,finish_append,finish_cons,
      List.append_assoc,List.cons_append]
    split
    · rw [← smul_sum,hg.zero,smul_zero]
    · simp
  · intro a x b c _ _ _ _
    simp only [across,← List.append_assoc]
    split
    · rw [← smul_sum,hg.zero,smul_zero]
    · simp
  · exact fun a x b ha hx _ => h.across_mixed hg.rows a x b ha hx
  · intro a ha
    rw [h.terminal_sum hg.rows ha,hg.sum,smul_zero]

def read (E H Y : P) (f : List P → A) : P → List P → A := front (load E H Y f)

def extend (E H Y : P) (g : P → List P → A) : List P → A :=
  assemble E H Y (across E H g)

theorem Cut.read_kernel (h : Cut E H) (hy : Y ≤ H) (hf : Cycle E Y f) :
    KernelRows E H Y (read E H Y f) :=
  h.front_kernel (load_sound _ _ _ _) (h.balance hy hf)

theorem Cut.extend_cycle (h : Cut E H) (hy : Y ≤ H) (hg : KernelRows E H Y g) :
    Cycle E Y (extend E H Y g) := by
  refine h.cycle hy (h.assemble_on hy _) ?_
  rw [extend,h.load_assemble (across_sound hg.rows)]
  exact h.across_balanced hg

theorem Cut.read_extend (h : Cut E H) (hg : KernelRows E H Y g) :
    read E H Y (extend E H Y g) = g := by
  rw [read,extend,h.load_assemble (across_sound hg.rows),h.front_across hg.rows]

theorem Cut.extend_read (h : Cut E H) (hy : Y ≤ H) (hf : Cycle E Y f) :
    extend E H Y (read E H Y f) = f := by
  have hg := h.read_kernel hy hf
  apply h.load_ext hy (h.extend_cycle hy hg).support hf.support
  rw [extend,h.load_assemble (across_sound hg.rows)]
  exact (h.recovery (load_sound _ _ _ _) (h.balance hy hf)).symm

omit [Fintype P] in
theorem Cut.read_point (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (hx : Point E H x) (hb : Inside H b) :
    read E H Y f x b = f (x :: raiseBy x b) :=
  (h.read_splice hy hf (a := []) (by simp [Inside]) hx.1
    (fun z hz => ⟨hx.rise.2.le.trans bot_le,hb z hz⟩)).symm

end
end CommutingLifts.LieVertices.Relative
