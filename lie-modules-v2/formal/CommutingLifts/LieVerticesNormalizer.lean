module
public import CommutingLifts.LieVerticesKernel

/-!
# The normalizer action on a Brauer quotient and its norm ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A] {P : Subgroup G}

abbrev NormGroup (P : Subgroup G) := Subgroup.normalizer (P : Set G)

theorem conjugate_mem (g : NormGroup P) (p : P) : g.val⁻¹ * p.val * g.val ∈ P :=
  (Subgroup.mem_normalizer_iff''.mp g.property _).mp p.property

def conjugate (g : NormGroup P) : invariantRing P A →+* invariantRing P A where
  toFun x := ⟨g.val • x.val, by
    intro p
    have h := invariant (x := x) (⟨_, conjugate_mem g p⟩ : P)
    rw [Subgroup.smul_def] at h
    convert congrArg (g.val • ·) h using 1
    simp [mul_smul, Subgroup.smul_def]⟩
  map_one' := Subtype.ext (smul_one _)
  map_mul' x y := Subtype.ext (smul_mul' _ _ _)
  map_zero' := Subtype.ext (smul_zero _)
  map_add' x y := Subtype.ext (smul_add _ _ _)

theorem conjugate_small (g : NormGroup P) {x : invariantRing P A} (h : Small P x.val) :
    Small P (conjugate g x).val := by
  obtain ⟨X, instX, actX, f, hf, h0, hsum⟩ := h
  let u (i : X) := g.val • f (g.val⁻¹ • i)
  refine ⟨X, instX, actX, u, ?_, ?_, ?_⟩
  · intro p i
    let q : P := ⟨_, conjugate_mem g p⟩
    have heq : f (q.val • (g.val⁻¹ • i)) = q.val • f (g.val⁻¹ • i) := hf q _
    simp only [q, mul_smul, smul_inv_smul] at heq
    change g.val • f (g.val⁻¹ • p.val • i) = p.val • g.val • f (g.val⁻¹ • i)
    rw [heq, smul_inv_smul]
  · intro i hi
    exact (congrArg (g.val • ·) (h0 _ (translate_fixed g.property hi))).trans (smul_zero _)
  · change ∑ i, g.val • f (g.val⁻¹ • i) = g.val • x.val
    rw [← hsum, ← Equiv.sum_comp (toPerm (β := X) g.val⁻¹) f, Finset.smul_sum]
    rfl

variable [Fintype G]

def normalAct (g : NormGroup P) : Brauer P A →+* Brauer P A :=
  Ideal.Quotient.lift _ ((br P).comp (conjugate g)) fun _ hx =>
    br_zero.mpr (conjugate_small g hx)

@[simp] theorem normalAct_br (g : NormGroup P) (x : invariantRing P A) :
    normalAct g (br P x) = br P (conjugate g x) := rfl

theorem normalAct_mul (g h : NormGroup P) (x : Brauer P A) :
    normalAct (g * h) x = normalAct g (normalAct h x) := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  change br P (conjugate (g * h) u) = br P (conjugate g (conjugate h u))
  exact congrArg (br P) (Subtype.ext (mul_smul g.val h.val u.val))

theorem normalAct_trivial (g : NormGroup P) (hg : g.val ∈ P) (x : Brauer P A) :
    normalAct g x = x := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (br P) (show conjugate g u = u from Subtype.ext (u.property ⟨_, hg⟩))

/-- Invariants under the action factoring through N(P)/P. -/
def localRing (P : Subgroup G) (A : Type) [Ring A] [MulSemiringAction G A] :
    Subring (Brauer P A) where
  carrier := {x | ∀ g : NormGroup P, normalAct g x = x}
  mul_mem' := by
    intro x y hx hy g
    rw [map_mul, hx g, hy g]
  add_mem' := by
    intro x y hx hy g
    rw [map_add, hx g, hy g]
  neg_mem' := by
    intro x hx g
    rw [map_neg, hx g]
  one_mem' := fun g => map_one (normalAct g)
  zero_mem' := fun g => map_zero (normalAct g)

def localize (P : Subgroup G) : invariantRing G A →+* localRing P A where
  toFun x := ⟨br P (restrict P x), fun g => congrArg (br P)
    (show conjugate g (restrict P x) = restrict P x from Subtype.ext (x.property g.val))⟩
  map_one' := Subtype.ext (((br P).comp (restrict P)).map_one)
  map_mul' x y := Subtype.ext (((br P).comp (restrict P)).map_mul x y)
  map_zero' := Subtype.ext (((br P).comp (restrict P)).map_zero)
  map_add' x y := Subtype.ext (((br P).comp (restrict P)).map_add x y)

def normalRep (q : FixedCosets P) : NormGroup P := ⟨rep q.val, normal_rep q⟩

def normalSum (x : Brauer P A) : Brauer P A :=
  ∑ q : FixedCosets P, normalAct (normalRep q) x

def InNorm (z : localRing P A) : Prop := ∃ x : Brauer P A, normalSum x = z.val

theorem localize_transfer (x : invariantRing P A) :
    (localize P (transfer P x)).val = normalSum (br P x) :=
  brauer_transfer x

theorem norm_iff_lift (z : localRing P A) :
    InNorm z ↔ ∃ a : invariantRing G A, Traced P a ∧ localize P a = z := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨transfer P u, ⟨u, rfl⟩, Subtype.ext ?_⟩
    rw [localize_transfer, show br P u = x from hu, hx]
  · rintro ⟨a, ⟨u, rfl⟩, rfl⟩
    exact ⟨_, (localize_transfer u).symm⟩

theorem InNorm.left {z : localRing P A} (h : InNorm z) (a : localRing P A) :
    InNorm (a * z) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨a.val * x, ?_⟩
  change normalSum _ = a.val * z.val
  rw [← hx]
  unfold normalSum
  rw [mul_sum]
  exact sum_congr rfl fun q _ => by rw [map_mul, a.property]

theorem InNorm.right {z : localRing P A} (h : InNorm z) (a : localRing P A) :
    InNorm (z * a) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x * a.val, ?_⟩
  change normalSum _ = z.val * a.val
  rw [← hx]
  unfold normalSum
  rw [sum_mul]
  exact sum_congr rfl fun q _ => by rw [map_mul, a.property]

end LieVertices

end
end CommutingLifts
