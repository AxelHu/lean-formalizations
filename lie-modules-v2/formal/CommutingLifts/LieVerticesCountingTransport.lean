module
public import CommutingLifts.LieVerticesCountingTail

/-!
# Conjugation, transporter fibres and passage to a subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Actual

variable {G X : Type} [Group G] [MulAction G X] {p : ℕ}
    {Q R T : Subgroup G}

def move (g : G) (Q : Subgroup G) := Q.map (MulAut.conj g).toMonoidHom

theorem mem_move (g x : G) : x ∈ move g Q ↔ g⁻¹ * x * g ∈ Q := by
  rw [move,Subgroup.mem_map_equiv]
  rfl

theorem move_mul (g a : G) (Q : Subgroup G) :
    move (g*a) Q = move g (move a Q) := by
  ext x
  simp only [mem_move,mul_inv_rev,mul_assoc]

theorem move_one (Q : Subgroup G) : move 1 Q = Q := by
  ext x
  simp only [mem_move,inv_one,one_mul,mul_one]

theorem move_conjugate (g : G) (Q : Subgroup G) : Conjugate Q (move g Q) :=
  ⟨g,mem_move g⟩

theorem move_le (g : G) : move g Q ≤ move g R ↔ Q ≤ R :=
  Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective

theorem move_normal (g : G) (Q : Subgroup G) :
    move g Q = Q ↔ g ∈ NormGroup Q := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    have ht := mem_move (Q := Q) g (g * x * g⁻¹)
    rw [h, ← mul_assoc g⁻¹, inv_mul_cancel_left, inv_mul_cancel_right] at ht
    exact ht.symm
  · intro h
    ext x
    rw [mem_move, h (g⁻¹ * x * g)]
    simp [mul_assoc]

def transporter [Fintype G] (Q R : Subgroup G) :=
  univ.filter (fun g : G => move g Q = R)

@[simp] theorem mem_transporter [Fintype G] {g : G} :
    g ∈ transporter Q R ↔ move g Q = R := by simp [transporter]

theorem transporter_card [Fintype G] (hc : Conjugate Q R) :
    (transporter Q R).card = Nat.card (NormGroup Q) := by
  obtain ⟨a,ha⟩ := hc
  have he : R = move a Q := by ext x; rw [mem_move,ha x]
  subst R
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_nbij' (a⁻¹ * ·) (a * ·) ?_ ?_ (fun g _ => mul_inv_cancel_left a g)
    (fun g _ => inv_mul_cancel_left a g)
  · intro g hg
    refine mem_filter.mpr ⟨mem_univ _, (move_normal _ _).mp ?_⟩
    rw [move_mul,mem_transporter.mp hg,← move_mul,inv_mul_cancel,move_one]
  · intro g hg
    apply mem_transporter.mpr
    rw [move_mul,(move_normal _ _).mpr (mem_filter.mp hg).2]

/-- Image of a subgroup of T in the ambient group. -/
def liftSub {T : Subgroup G} (V : Subgroup T) : Subgroup G := V.map T.subtype

theorem lift_le (V : Subgroup T) : liftSub V ≤ T := Subgroup.map_subtype_le _

theorem lift_injective : Function.Injective (liftSub (T := T)) :=
  Subgroup.map_injective T.subtype_injective

theorem lift_order {U V : Subgroup T} : liftSub U ≤ liftSub V ↔ U ≤ V :=
  Subgroup.map_le_map_iff_of_injective T.subtype_injective

theorem lift_restrict (h : Q ≤ T) : liftSub (Q.subgroupOf T) = Q :=
  Subgroup.map_subgroupOf_eq_of_le h

theorem lift_height (p : ℕ) (V : Subgroup T) :
    height p (liftSub V) = height p V :=
  congrArg (Nat.log p) (Subgroup.card_map_of_injective T.subtype_injective)

theorem lift_supported {V : Subgroup T} :
    Supported (liftSub V) X p ↔ Supported V X p := by
  rw [supported_iff,supported_iff]
  have hm (x : T) (hx : x ∈ V) : x.val ∈ liftSub V := ⟨x,hx,rfl⟩
  constructor
  · intro h
    exact ⟨fun x hx y hy => Subtype.ext (h.abelian _ (hm x hx) _ (hm y hy)),
      fun x hx => Subtype.ext (h.exponent _ (hm x hx)),
      fun x hx a ha => Subtype.ext (h.free _ (hm x hx) a ha)⟩
  · intro h
    constructor
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (h.abelian _ hx _ hy)
    · rintro _ ⟨x,hx,rfl⟩
      exact congrArg Subtype.val (h.exponent _ hx)
    · rintro _ ⟨x,hx,rfl⟩ a ha
      exact congrArg Subtype.val (h.free _ hx a ha)

end
end CommutingLifts.LieVertices.Counting
