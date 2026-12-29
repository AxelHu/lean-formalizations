import QuadDistances

/-! A single condition on the images of every word. This section passes
from squared to ordinary distances before applying the tree estimate. -/

noncomputable section
namespace Critical.Cantor.Quad

variable {K : Set Point} {N : ℕ} {d R : ℝ} {g : Point → ℝ}

def Family (K : Set Point) (g : Point → ℝ) (N : ℕ) (d : ℝ) :=
  ∀ w : List Bool, ∀ i : Bool, ∀ R : ℝ, 0 < R → Width K (g ∘ word w) R →
    Buffer K (g ∘ word w) i N (d*R)

theorem Family.mono {N' : ℕ} {d' : ℝ} (a : Family K g N d)
    (s : N ≤ N') (t : d' ≤ d) : Family K g N' d' := by
  intro w i R p h
  exact (a w i R p h).mono s (mul_le_mul_of_nonneg_right t p.le)

theorem buffer_child (k : Attractor K) {i : Bool} (p : 0 < R)
    (b : Buffer K g i N R) : Width K (g ∘ branch i) R := by
  obtain ⟨w,_,incl,h⟩ := b
  obtain ⟨x,hx,he⟩ := incl k.start
  obtain ⟨_,⟨y,hy,rfl⟩,eq⟩ := h 0 k.start (g (word w 0) + R)
    (by rw [add_sub_cancel_left,abs_of_pos p])
  refine ⟨y,hy,x,hx,?_⟩
  simp only [Function.comp_apply,he,eq,add_sub_cancel_left,abs_of_pos p,le_refl]

theorem Family.width (k : Attractor K) (a : Family K g N d)
    (pd : 0 < d) (p : 0 < R) (h : Width K g R) (w : List Bool) :
    Width K (g ∘ word w) (d^w.length * R) := by
  induction w using List.reverseRecOn with
  | nil => simpa [word] using h
  | append_singleton w i ih =>
    have b := buffer_child k (i := i) (mul_pos pd (mul_pos (pow_pos pd w.length) p))
      (a w i _ (by positivity) ih)
    rw [append,List.length_append,List.length_singleton,pow_succ',mul_assoc]
    exact b

theorem upper_width (k : Attractor K) (c : Continuous g) (nn : ∀ x, 0 ≤ g x)
    (p : 0 < R) (b : Width K g R) :
    ∃ M : ℝ, R ≤ M ∧ (∀ x ∈ K, g x ≤ M) ∧ Width K (fun x => (g x)^2) (M*R) := by
  obtain ⟨z,hz,hi⟩ := k.compact.exists_isMaxOn k.ne c.continuousOn
  obtain ⟨x,hx,y,hy,big⟩ := b
  have u : R + min (g x) (g y) ≤ g z := by
    rcases le_total (g x) (g y) with r | r
    · rw [abs_of_nonpos (sub_nonpos.mpr r)] at big
      rw [min_eq_left r]
      linarith [show g y ≤ g z from hi hy]
    · rw [abs_of_nonneg (sub_nonneg.mpr r)] at big
      rw [min_eq_right r]
      linarith [show g x ≤ g z from hi hx]
  obtain ⟨a,ha,eq⟩ : ∃ a ∈ K, g a = min (g x) (g y) := by
    rcases le_total (g x) (g y) with r | r
    · exact ⟨x,hx,(min_eq_left r).symm⟩
    · exact ⟨y,hy,(min_eq_right r).symm⟩
  rw [← eq] at u
  refine ⟨g z,by linarith [nn a],fun x hx => hi hx,z,hz,a,ha,?_⟩
  have m := mul_le_mul_of_nonneg_left (show R ≤ g z-g a by linarith) (nn z)
  have l := mul_nonneg (nn a) (show 0 ≤ g z-g a by linarith)
  exact le_trans (by linarith only [m,l] : g z*R ≤ (g z)^2-(g a)^2) (le_abs_self _)

theorem lift_buffer (k : Attractor K) (nn : ∀ x, 0 ≤ g x)
    {M : ℝ} (lo : R ≤ M) (hi : ∀ x ∈ K, g x ≤ M)
    (pd : 0 < d) (p : 0 < R) {i : Bool}
    (b : Buffer K (fun x => (g x)^2) i N (d*(M*R))) :
    Buffer K g i N ((d/4)*R) := by
  obtain ⟨w,len,incl,h⟩ := b
  refine ⟨w,len,incl,?_⟩
  intro x hx y hy
  let t := g (word w x)
  have nm := p.trans_le lo
  have nt : 0 ≤ t := nn _
  have ht : t ≤ M := hi _ (k.in_word w hx)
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

theorem distance_family (k : Attractor K) (test : Uniform K N d) (pd : 0 < d)
    (z : Point) : Family K (distance z) N (d/4) := by
  intro w i R p h
  have con : Continuous (distance z ∘ word w) :=
    (distance_continuous z).comp (LipschitzWith.of_dist_le'
      (K := (1 : NNReal)) (fun x y => by simpa using (word_short k w).2 x y)).continuous
  have nn : ∀ x, 0 ≤ (distance z ∘ word w) x := fun _ => Real.sqrt_nonneg _
  obtain ⟨M,lo,hi,b⟩ := upper_width k con nn p h
  apply lift_buffer k nn lo hi pd p
  have e : (fun x => ((distance z ∘ word w) x)^2) = square z ∘ word w :=
    funext fun x => recover _ _
  rw [e] at b ⊢
  exact test ((squared z).precompose w) i _ (mul_pos (p.trans_le lo) p) b

theorem families (k : Attractor K) :
    ∃ (N : ℕ) (d : ℝ), 0 < N ∧ 0 < d ∧ d < 1 ∧
      (∀ g, Rep g → Family K g N d) ∧
      ∀ z, Family K (distance z) N d := by
  obtain ⟨N,d,p,u,h⟩ := uniform_buffer k
  refine ⟨N+1,d/4,by omega,by positivity,by linarith,?_,?_⟩
  · intro g a w i R r b
    exact (h (a.precompose w) i R r b).mono (by omega)
      (mul_le_mul_of_nonneg_right (by linarith) r.le)
  · exact fun z => (distance_family k h p z).mono (by omega) le_rfl

end Critical.Cantor.Quad
