import NearbyPanel

/-! The same numerical panel criterion works after taking square
roots. This applies to arbitrary translated, nonsingular affine
changes of coordinates in the distance function. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {N : ℕ} {d R : ℝ} {g : Point → ℝ}

theorem buffer_child (k : Small z) {i : Bool} (p : 0 < R)
    (b : Buffer z k.limitSet g i N R) : Width k.limitSet (g ∘ act z [i]) R := by
  obtain ⟨w,_,incl,h⟩ := b
  obtain ⟨x,hx,he⟩ := incl k.start
  obtain ⟨_,⟨y,hy,rfl⟩,eq⟩ := h 0 k.start (g (act z w 0) + R)
    (by rw [add_sub_cancel_left,abs_of_pos p])
  refine ⟨y,hy,x,hx,?_⟩
  simp only [Function.comp_apply,he,eq,add_sub_cancel_left,abs_of_pos p,le_refl]

theorem Family.width (k : Small z) (a : Family z k.limitSet g N d)
    (pd : 0 < d) (p : 0 < R) (h : Width k.limitSet g R) (w : List Bool) :
    Width k.limitSet (g ∘ act z w) (d^w.length * R) := by
  induction w using List.reverseRecOn with
  | nil => simpa [act,affineWord] using h
  | append_singleton w i ih =>
    have b := buffer_child k (i := i) (mul_pos pd (mul_pos (pow_pos pd w.length) p))
      (a w i _ (by positivity) ih)
    rw [compose,List.length_append,List.length_singleton,pow_succ',mul_assoc]
    exact b

theorem upper_width (k : Small z) (c : Continuous g) (nn : ∀ x, 0 ≤ g x)
    (p : 0 < R) (b : Width k.limitSet g R) :
    ∃ M : ℝ, R ≤ M ∧ (∀ x ∈ k.limitSet, g x ≤ M) ∧ Width k.limitSet (fun x => (g x)^2) (M*R) := by
  obtain ⟨z,hz,hi⟩ := k.compact.exists_isMaxOn ⟨_,k.start⟩ c.continuousOn
  obtain ⟨x,hx,y,hy,big⟩ := b
  have u : R + min (g x) (g y) ≤ g z := by
    rcases le_total (g x) (g y) with r | r
    · rw [abs_of_nonpos (sub_nonpos.mpr r)] at big
      rw [min_eq_left r]
      linarith [show g y ≤ g z from hi hy]
    · rw [abs_of_nonneg (sub_nonneg.mpr r)] at big
      rw [min_eq_right r]
      linarith [show g x ≤ g z from hi hx]
  obtain ⟨a,ha,eq⟩ : ∃ a ∈ k.limitSet, g a = min (g x) (g y) := by
    rcases le_total (g x) (g y) with r | r
    · exact ⟨x,hx,(min_eq_left r).symm⟩
    · exact ⟨y,hy,(min_eq_right r).symm⟩
  rw [← eq] at u
  refine ⟨g z,by linarith [nn a],fun x hx => hi hx,z,hz,a,ha,?_⟩
  have m := mul_le_mul_of_nonneg_left (show R ≤ g z-g a by linarith) (nn z)
  have l := mul_nonneg (nn a) (show 0 ≤ g z-g a by linarith)
  exact le_trans (by linarith only [m,l] : g z*R ≤ (g z)^2-(g a)^2) (le_abs_self _)

theorem lift_buffer (k : Small z) (nn : ∀ x, 0 ≤ g x)
    {M : ℝ} (lo : R ≤ M) (hi : ∀ x ∈ k.limitSet, g x ≤ M)
    (pd : 0 < d) (p : 0 < R) {i : Bool}
    (b : Buffer z k.limitSet (fun x => (g x)^2) i N (d*(M*R))) :
    Buffer z k.limitSet g i N ((d/4)*R) := by
  obtain ⟨w,len,incl,h⟩ := b
  refine ⟨w,len,incl,?_⟩
  intro x hx y hy
  let t := g (act z w x)
  have nm := p.trans_le lo
  have nt : 0 ≤ t := nn _
  have ht : t ≤ M := hi _ (k.maps w hx)
  have pos := mul_pos pd (mul_pos nm p)
  obtain ⟨u,_,eq⟩ := h x hx (t^2-d*(M*R)) (by
    change |t^2-d*(M*R)-t^2| ≤ _
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos pos])
  change (g u)^2 = t^2-d*(M*R) at eq
  have gap : d*R ≤ t := by
    apply le_of_mul_le_mul_left _ nm
    linarith only [eq,sq_nonneg (g u),mul_le_mul_of_nonneg_right ht nt]
  change |y-t| ≤ d/4*R at hy
  have ny : 0 ≤ y := by linarith [(abs_le.mp hy).1,mul_pos pd p]
  have ymax : y + t ≤ 4*M := by
    linarith only [(abs_le.mp hy).2,gap,ht,nm]
  have good : |y^2-t^2| ≤ d*(M*R) := by
    rw [show y^2-t^2=(y-t)*(y+t) by ring,abs_mul,abs_of_nonneg (add_nonneg ny nt)]
    exact (mul_le_mul hy ymax (add_nonneg ny nt) (by positivity)).trans_eq (by ring)
  obtain ⟨v,hv,e⟩ := h x hx (y^2) good
  refine ⟨v,hv,?_⟩
  change (g v)^2 = y^2 at e
  have m := congrArg Real.sqrt e
  rwa [Real.sqrt_sq (nn _),Real.sqrt_sq ny] at m

theorem sqrt_family (k : Small z) (c : Continuous g) (nn : ∀ x, 0 ≤ g x)
    (test : Family z k.limitSet (fun x => (g x)^2) N d) (pd : 0 < d) :
    Family z k.limitSet g N (d/4) := by
  intro w i R p h
  have con := c.comp (act_continuous z w)
  have non : ∀ x, 0 ≤ (g ∘ act z w) x := fun _ => nn _
  obtain ⟨M,lo,hi,b⟩ := upper_width k con non p h
  exact lift_buffer k non lo hi pd p (test w i _ (mul_pos (p.trans_le lo) p) b)

end Critical.Cantor.Near
end
