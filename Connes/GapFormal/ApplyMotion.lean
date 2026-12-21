import Connes.GapFormal.Coupled

/-! Dinur/paper/costmoving.tex, eq:moving. Control the interior cross
term at the displaced center, including the change of the two means. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset

section
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 1200000

section
variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s : ℝ}

/-- Young's inequality for the real inner product of complex vectors. -/
lemma ip_young (a b : ι → ℂ) (s : ℝ) :
    2*s*ip a b ≤ N₂ a+s^2*N₂ b := by
  have h := sq_nonnegative (a-s • b)
  rw [sq_sub,sq_scale,ip_smul_r] at h
  linarith only [h]

/-- Bound the error in the cross term after shifting both vectors. -/
private lemma shifted_cross {a b r w : ι → ℂ} {V : ℝ} (hs : 0 < s)
    (he : N₂ a+N₂ b ≤ V) (hd : N₂ r+N₂ w ≤ s^2*V) :
    2*ip a b ≤ 2*ip (a-r) (b-w)+(2+s)*s*V := by
  have h := sq_nonnegative (r+w)
  rw [sq_plus] at h
  have k := ip_young w a s
  rw [ip_sym w a] at k
  rw [ip_sub_l,ip_sub_r,ip_sub_r]
  apply le_of_mul_le_mul_left _ hs
  linarith only [k,ip_young r b s,mul_nonneg hs.le h,hd,
    mul_le_mul_of_nonneg_left hd hs.le,mul_le_mul_of_nonneg_left he (sq_nonneg s)]

/-- Bound the correlated pairing above by the independent pairing plus variance costs. -/
lemma Coupled.ip_upper (h : Coupled p q μ s) (f : X → ι → ℂ) (g : Y → ι → ℂ) :
    2*μ.E (fun z => ip (f z.1) (g z.2)) ≤
      2*ip (p.mean f) (q.mean g) + s*(var p f + var q g) := by
  have he := h.corr f g zero_lt_one
  rw [inv_one,one_mul,one_mul] at he
  linarith only [he,le_abs_self (μ.E (fun z => ip (f z.1) (g z.2))-ip (p.mean f) (q.mean g))]

/-- Bound the independent pairing above by the correlated pairing plus variance costs. -/
lemma Coupled.ip_lower (h : Coupled p q μ s) (f : X → ι → ℂ) (g : Y → ι → ℂ) :
    2*ip (p.mean f) (q.mean g) ≤
      2*μ.E (fun z => ip (f z.1) (g z.2)) + s*(var p f + var q g) := by
  have he := h.corr f g zero_lt_one
  rw [inv_one,one_mul,one_mul] at he
  linarith only [he,neg_le_abs (μ.E (fun z => ip (f z.1) (g z.2))-ip (p.mean f) (q.mean g))]

variable [DecidableEq ι] (L : Family p ι) (R : Family q ι)

omit [DecidableEq ι] in
/-- Control the squared norm of the mean residual by the full spread. -/
lemma Family.mean_bound (C : ι → ℂ) :
    N₂ (p.mean L.U-L.M *ᵥ C) ≤ p.spread L.U C := by
  simpa only [L.mean_residual] using (p.jensen (L.residual C)).trans (L.residual_le C)

/-- The contribution of the two shifted projections and the correlation, with the precise (3+s)s
multiplier. -/
theorem Coupled.cross_error (h : Coupled p q μ s) (hs : 0 < s) (C : ι → ℂ) :
    2*μ.E (fun z => ip (L.residual C z.1) (R.residual C z.2)) ≤
    2*ip (p.mean L.U-smooth s L.M *ᵥ C) (q.mean R.U-smooth s R.M *ᵥ C) +
      (3+s)*s*(p.spread L.U C + q.spread R.U C) := by
  have h₁ := h.ip_upper (L.residual C) (R.residual C)
  rw [L.mean_residual,R.mean_residual] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add
    ((var_le p _).trans (L.residual_le C)) ((var_le q _).trans (R.residual_le C))) hs.le
  have h₃ := add_le_add (L.movement hs.le C) (R.movement hs.le C)
  rw [← mul_add] at h₃
  have h₄ := shifted_cross hs (add_le_add (L.mean_bound C) (R.mean_bound C)) h₃
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h₄
  linarith only [h₁,h₂,h₄]

end

/-! The exterior error on the common
vector uses two positive commuting complements. -/
variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s : ℝ}
  {L : Family p ι} {R : Family q ι}

/-- The complement of an orthogonal projection is an orthogonal projection. -/
lemma orth_complement {P : Op ι} (h : Orth P) : Orth (1-P) where
  star := by rw [conjTranspose_sub,conjTranspose_one,h.star]
  sq := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,h.sq,sub_self,sub_zero]

/-- Exterior components on the same vector pair nonnegatively. -/
lemma Opposite.both_out (h : Opposite L R) (x : X) (y : Y) (C : ι → ℂ) :
    0 ≤ ip (L.outside C x) (R.outside C y) := by
  have e : (1-L.P x)*(1-R.P y) = (1-R.P y)*(1-L.P x) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,h x y]
    abel
  have h₁ := orth_complement (L.orth x)
  have h₂ := orth_complement (R.orth y)
  have he := (h₁.joint h₂ e).energy C
  rw [← mulVec_mulVec,← h₁.star,← ip_adj,h₁.star,sub_mulVec,sub_mulVec,
    one_mulVec] at he
  simp only [sub_mulVec,one_mulVec] at he
  exact (sq_nonnegative _).trans_eq he

/-- The mean exterior components also pair nonnegatively. -/
lemma Opposite.means_out (h : Opposite L R) (C : ι → ℂ) :
    0 ≤ ip (C-L.M *ᵥ C) (C-R.M *ᵥ C) := by
  rw [← L.mean_outside,← R.mean_outside,p.ip_mean]
  apply p.nn
  intro x
  rw [q.mean_ip]
  exact q.nn fun y => h.both_out x y C

/-- Bound the change in the paired projected means under simultaneous smoothing. -/
lemma Opposite.shift_product (h : Opposite L R) (hs : 0 ≤ s) (hu : s ≤ 1)
    (C : ι → ℂ) :
    ip (smooth s L.M *ᵥ C) (smooth s R.M *ᵥ C) ≤
      ip (L.M *ᵥ C) (R.M *ᵥ C) + s*(p.spread L.U C+q.spread R.U C) := by
  obtain ⟨hr,hr'⟩ := coeff_bounds hs
  have he : 0 ≤ 2*coefficient s - coefficient s^2 := by
    linarith only [hr,pow_two (coefficient s),
      mul_le_of_le_one_right hr (hr'.trans hu)]
  have h₁ := mul_nonneg he (h.means_out C)
  have h₂ := mul_le_mul hr' (add_le_add (L.external_le C) (R.external_le C))
    (add_nonneg (L.outside_nn C) (R.outside_nn C)) hs
  simp only [smooth_action _ hs,ip_add_l,ip_add_r,ip_smul_l,ip_smul_r,
    ip_sub_l,ip_sub_r,ip_sym (L.M *ᵥ C) C] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- The mean of the squared exterior norm is expressed as the full norm minus the joint inner
product. -/
theorem Opposite.outside_error (h : Opposite L R) (w : Coupled p q μ s)
    (hs : 0 ≤ s) (hu : s ≤ 1) (C : ι → ℂ) :
    μ.E (fun z => N₂ C - ip (L.applied C z.1) (R.applied C z.2)) ≤
      N₂ C - ip (smooth s L.M *ᵥ C) (smooth s R.M *ᵥ C) +
        3/2*s*(p.spread L.U C+q.spread R.U C) := by
  have h₁ := w.ip_lower (L.applied C) (R.applied C)
  rw [L.mean_applied,R.mean_applied] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add
    ((L.var_applied_le C).trans (L.external_le C))
    ((R.var_applied_le C).trans (R.external_le C))) hs
  rw [μ.sub,μ.const]
  linarith only [h₁,h₂,h.shift_product hs hu C]

end

/-! Dinur/paper/costmoving.tex. Pointwise identities on the four
orthogonal blocks of two commuting projections (sec:moving). -/
section
set_option maxHeartbeats 1000000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} (L : Family p ι) (R : Family q ι)

/-- Sum of the two squared changes at a single pair of questions. -/
def whole (x : X) (y : Y) (z : ι → ℂ) :=
  N₂ (z-L.U x) + N₂ (z-R.U y)

/-- Joint cut for two opposite prompts. -/
def joint (x : X) (y : Y) := L.P x*R.P y

/-- Sum of the two displacement energies inside the joint image. -/
def inside (x : X) (y : Y) (z : ι → ℂ) :=
  N₂ (joint L R x y *ᵥ (z-L.U x)) + N₂ (joint L R x y *ᵥ (z-R.U y))

/-- Squared norm with the projected component weighted by t. -/
def weight (t : ℝ) (P : Op ι) (v : ι → ℂ) := N₂ v + (t-1)*N₂ (P *ᵥ v)

variable {L R} {x : X} {y : Y} {z : ι → ℂ}

/-- Bound a squared norm by two comparison energies and their cross term. -/
lemma change_identity (a b C : ι → ℂ) :
    N₂ C ≤ N₂ a+N₂ b + 2*ip (C-a) (C-b) := by
  have h := sq_nonnegative (C-(a+b))
  rw [sq_sub,sq_plus,ip_add_r] at h
  rw [ip_sub_l,ip_sub_r,ip_sub_r,ip_self,ip_sym a C]
  linarith only [h]

namespace Opposite
variable (h : Opposite L R)
include h

/-- The two opposite projections have an orthogonal product. -/
lemma orth (x : X) (y : Y) : Orth (joint L R x y) :=
  (L.orth x).joint (R.orth y) (h x y)

/-- The left vector already lies in its own range. -/
lemma left (x : X) (y : Y) :
    joint L R x y *ᵥ L.U x = R.P y *ᵥ L.U x := by
  rw [joint,h x y,← mulVec_mulVec,L.fixed]

/-- The energy lost at the joint cut is the sum of the opposite leakages. -/
lemma exterior_eq (hz : joint L R x y *ᵥ z = z) :
    whole L R x y z - inside L R x y z =
      N₂ (R.outside (L.U x) y) + N₂ (L.outside (R.U y) x) := by
  have hr : joint L R x y *ᵥ R.U y = L.P x *ᵥ R.U y := by
    rw [joint,← mulVec_mulVec,R.fixed]
  have e (a : ι → ℂ) :
      N₂ (z-a)-N₂ (joint L R x y *ᵥ (z-a)) = N₂ (a-joint L R x y *ᵥ a) := by
    rw [← (h.orth x y).complement,mulVec_sub,hz,show z-a-(z-joint L R x y *ᵥ a) =
      -(a-joint L R x y *ᵥ a) by abel]
    simp only [← ip_self,ip,star_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  unfold whole inside
  rw [add_sub_add_comm,e,e,h.left,hr]
  rfl

/-- The projected cross term is the pairing of the two local residuals. -/
lemma residual_cross (x : X) (y : Y) (C : ι → ℂ) :
    ip (joint L R x y *ᵥ (L.U x-C)) (joint L R x y *ᵥ (R.U y-C)) =
      ip (L.residual C x) (R.residual C y) := by
  have hu : L.P x *ᵥ L.residual C x = L.residual C x := by
    simp only [Family.residual,Family.applied,mulVec_sub,L.fixed,(L.orth x).applied]
  have hv : R.P y *ᵥ R.residual C y = R.residual C y := by
    simp only [Family.residual,Family.applied,mulVec_sub,R.fixed,(R.orth y).applied]
  rw [← (L.orth x).cross (R.orth y) _ _ (h x y) hu hv]
  have h₁ : L.P x*R.P y*L.P x = L.P x*R.P y := by
    rw [Matrix.mul_assoc,← h x y,← Matrix.mul_assoc,(L.orth x).sq]
  simp only [joint,Family.residual,Family.applied,mulVec_sub,mulVec_mulVec,h₁,
    Matrix.mul_assoc (L.P x) (R.P y) (R.P y),(R.orth y).sq]

/-- Bound one weighted displacement by local errors and the two projected means. -/
theorem pointwise (hz : joint L R x y *ᵥ z = z) (C : ι → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    weight t (joint L R x y) (z-C) ≤
      t*inside L R x y z + 2*t*ip (L.residual C x) (R.residual C y) +
        (N₂ C-ip (L.applied C x) (R.applied C y)) := by
  let P := joint L R x y
  have hP := h.orth x y
  have h₀ : N₂ (P *ᵥ C) = ip (L.applied C x) (R.applied C y) := by
    unfold Family.applied
    rw [hP.energy,ip_adj,(L.orth x).star,mulVec_mulVec]
    rfl
  have he : N₂ (z-C) - N₂ (P *ᵥ (z-C)) = N₂ C-N₂ (P *ᵥ C) := by
    rw [mulVec_sub,hz,sq_sub,sq_sub,hP.reduce _ _ hz]
    ring
  have u := change_identity (P *ᵥ (z-L.U x)) (P *ᵥ (z-R.U y)) (P *ᵥ (z-C))
  rw [← mulVec_sub,← mulVec_sub,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,
    h.residual_cross] at u
  change N₂ (z-C)+(t-1)*N₂ (P *ᵥ (z-C)) ≤ _
  unfold inside
  linarith only [he,h₀,mul_le_mul_of_nonneg_left u ht]

end Opposite

end

/-! Dinur/paper/costmoving.tex, eq:dispmass. Total fluctuation about
the midpoint, and the cost of displacing it from a fixed vector. -/
section
set_option maxHeartbeats 1200000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s t k c : ℝ}
  (L : Family p ι) (R : Family q ι)

/-- Midpoint of the two marginal vector means. -/
def center := p.center q L.U R.U
/-- Sum of both mean square distances from the proposed center. -/
def spread (C : ι → ℂ) := p.spread L.U C + q.spread R.U C
/-- Total spread about the midpoint. -/
def total := spread L R (center L R)

/-- The midpoint spread is nonnegative. -/
lemma total_nn : 0 ≤ total L R :=
  add_nonneg (p.spread_nn ..) (q.spread_nn ..)

/-- Subtract twice the midpoint energy from the sum of raw moments. -/
lemma total_eq : total L R = p.E (fun x => N₂ (L.U x))+q.E (fun y => N₂ (R.U y)) -
    2*N₂ (center L R) := by
  have h := p.center_eq q L.U R.U
  unfold Draw.variation at h
  unfold total spread center
  linarith only [h]

/-- Separate marginal variances from the mismatch of the two means. -/
lemma total_var : total L R =
    var p L.U+var q R.U + N₂ (p.mean L.U-q.mean R.U)/2 := by
  rw [total_eq,center,Draw.center,sq_scale,sq_plus,var,var,sq_sub]
  ring

/-- The midpoint spread covers both marginal variances. -/
lemma var_bound : var p L.U + var q R.U ≤ total L R := by
  rw [total_var]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonnegative _) (by norm_num))

/-- Moving away from the midpoint costs twice the squared displacement. -/
lemma spread_eq (C : ι → ℂ) : spread L R C = total L R + 2*N₂ (C-center L R) := by
  have h := p.polarize q L.U R.U C
  rw [Draw.variation,sq_sub,ip_sym _ C] at h
  rw [total_eq,sq_sub]
  unfold center spread
  linarith only [h]

/-- Correlation bounds the fluctuation of the two one-question arrays. -/
theorem covered (w : Coupled p q μ s) (hs : 0 ≤ s) (Z : X → Y → ι → ℂ) :
    (1-s)*total L R ≤ 2*μ.E (fun z => whole L R z.1 z.2 (Z z.1 z.2)) := by
  have u : μ.E (fun z => N₂ (L.U z.1-R.U z.2)) ≤
      2*μ.E (fun z => whole L R z.1 z.2 (Z z.1 z.2)) := by
    rw [← μ.scale]
    apply μ.mono
    rintro ⟨x,y⟩
    have e : L.U x-R.U y = (Z x y-R.U y)-(Z x y-L.U x) := by abel
    simp only [whole,e,sq_sub (Z x y-R.U y)]
    have h := sq_nonnegative ((Z x y-R.U y)+(Z x y-L.U x))
    rw [sq_plus] at h
    linarith only [h]
  refine le_trans ?_ u
  have h := w.ip_upper L.U R.U
  have h' := mul_le_mul_of_nonneg_left (var_bound L R) hs
  simp only [sq_sub,μ.sub,μ.add,μ.scale]
  rw [w.left (fun x => N₂ (L.U x)),w.right (fun y => N₂ (R.U y))]
  have hz := sq_nonnegative (p.mean L.U-q.mean R.U)
  rw [sq_sub] at hz
  have e := total_var L R
  rw [sq_sub] at e
  unfold var at e h h'
  linarith only [e,h,h',hz]

/-- Apply the weighted triangle estimate to a moving vector and its error. -/
private lemma move_triangle {a b : ι → ℂ} {d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : N₂ a ≤ c*d) : N₂ (a+b) ≤ (1+c)*(d+N₂ b) := by
  have hb := sq_nonnegative b
  have he : 2*ip a b ≤ d+c*N₂ b := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (d-c*N₂ b),cauchy a b,mul_le_mul_of_nonneg_right h hb]
  rw [sq_plus]
  linarith only [he,h]

/-- The same choice works for every comparison vector. -/
theorem displacement [DecidableEq ι] {a b C : ι → ℂ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (ha : smooth s L.M *ᵥ a = p.mean L.U) (hb : smooth s R.M *ᵥ b = q.mean R.U)
    (h : Feasible (smooth s L.M) (smooth s R.M) t k c (p.mean L.U) (q.mean R.U) a b C) :
    spread L R C ≤ (1+c)*total L R ∧
    ∀ ξ, N₂ (C-ξ) ≤ (1+c)*(spread L R ξ/2) := by
  have u : N₂ (C-center L R) ≤ c*(total L R/2) := by
    rw [total_eq]
    refine h.2.trans (mul_le_mul_of_nonneg_left ?_ hc)
    change _ - N₂ (center L R) ≤ _
    linarith only [L.support hs ha,R.support hs hb]
  refine ⟨by rw [spread_eq]; linarith only [u],fun ξ => ?_⟩
  have e : C-ξ = (C-center L R)+(center L R-ξ) := by abel
  rw [e,spread_eq,sq_sub ξ,ip_sym ξ,add_comm (N₂ ξ)]
  have v := move_triangle (b := center L R-ξ) hc (div_nonneg (total_nn L R) (by norm_num)) u
  rw [sq_sub (center L R)] at v
  convert v using 1
  ring

end

/-! Sum the interior and exterior
estimates over the conditional distribution using the same center. -/
set_option maxHeartbeats 1100000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
  {p : Draw X} {q : Draw Y} {s t k c : ℝ}
  (L : Family p ι) (R : Family q ι) (μ : Draw (X × Y)) (Z : X → Y → ι → ℂ)

/-- Full charge at the given coupling. -/
def d := μ.E fun z => whole L R z.1 z.2 (Z z.1 z.2)

/-- Inside charge. -/
def dIn := μ.E fun z => inside L R z.1 z.2 (Z z.1 z.2)

/-- The weighted norm used to transfer a losing event. -/
def bill (t : ℝ) (C : ι → ℂ) :=
  μ.E fun z => weight t (joint L R z.1 z.2) (Z z.1 z.2-C)

variable {L R μ Z} {a b C : ι → ℂ}

namespace Opposite
variable (h : Opposite L R) (w : Coupled p q μ s)
    (hz : ∀ x y, joint L R x y *ᵥ Z x y = Z x y)
include h w hz

/-- Sum both exterior estimates and charge the correlation correction to the midpoint spread. -/
lemma leak_sum (hs : 0 ≤ s) (ha : smooth s L.M *ᵥ a = p.mean L.U)
    (hb : smooth s R.M *ᵥ b = q.mean R.U) :
    ip (p.mean L.U) (a-smooth s R.M *ᵥ a)+ip (q.mean R.U) (b-smooth s L.M *ᵥ b) ≤
      d L R μ Z - dIn L R μ Z + 9/4*s*total L R := by
  have hl := h.leakage w hs a ha
  have hr := h.symm.leakage w.swap hs b hb
  rw [Draw.map_E] at hr
  have e := μ.cong fun z => h.exterior_eq (hz z.1 z.2)
  rw [μ.sub,μ.add] at e
  unfold d dIn
  simp only [Prod.fst_swap,Prod.snd_swap] at hr
  linarith only [hl,hr,e,mul_le_mul_of_nonneg_left (var_bound L R)
    (show 0 ≤ 9/4*s by positivity)]

/-- Before rounding the coefficient of the correlation loss. -/
lemma aggregate (hs : 0 < s) (hu : s ≤ 1) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (ha : smooth s L.M *ᵥ a = p.mean L.U) (hb : smooth s R.M *ᵥ b = q.mean R.U)
    (he : Feasible (smooth s L.M) (smooth s R.M) t k c (p.mean L.U) (q.mean R.U) a b C) :
    bill L R μ Z t C ≤
      k*d L R μ Z+(t-k)*dIn L R μ Z +
      (t*(3+s)+3/2)*s*spread L R C + (9*k/4)*s*total L R := by
  have u := μ.mono fun z => h.pointwise (hz z.1 z.2) C ht
  rw [μ.add,μ.add,μ.scale,μ.scale] at u
  have le₁ := mul_le_mul_of_nonneg_left (h.leak_sum w hz hs.le ha hb) hk
  have le₂ := mul_le_mul_of_nonneg_left (w.cross_error L R hs C) ht
  have le₃ := h.outside_error w hs.le hu C
  unfold bill dIn spread
  unfold dIn at le₁
  linarith only [u,le₁,le₂,le₃,he.1]

end Opposite

/-- The coefficient multiplying the unprojected displacement. -/
def H (t k c s : ℝ) := k+14*(1+c)*t*s/(1-s)

/-- Collect displacement and information terms at the stated scalar coefficients. -/
private lemma collect {u v D I B : ℝ}
    (hs : 0 < s) (hu : s ≤ 1/32) (ht : 1 ≤ t) (hk : 0 ≤ k) (hkt : k ≤ t) (hc : 0 ≤ c)
    (ha : B ≤ k*D+(t-k)*I + (t*(3+s)+3/2)*s*v+(9*k/4)*s*u)
    (hb : v ≤ (1+c)*u) (hd : (1-s)*u ≤ 2*D) (hn : 0 ≤ u) :
    B ≤ H t k c s*D+(t-k)*I := by
  have ht' : 0 ≤ t := by linarith
  have he : t*(3+s)+3/2+9*k/4 ≤ 7*t := by
    linarith only [ht,hkt,mul_le_mul_of_nonneg_left hu ht']
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ (t*(3+s)+3/2)*s by positivity)
  have h₂ := mul_le_mul_of_nonneg_right he (show 0 ≤ s*(1+c)*u by positivity)
  have h₃ : 7*t*(s*(1+c)*u) ≤ 14*(1+c)*t*s/(1-s)*D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 1-s)]
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 7*t*s*(1+c) by positivity)]
  unfold H
  linarith only [ha,h₁,h₂,h₃,show 0 ≤ k*c*s*u by positivity]

/-- Both vector estimates at once. No regularity of Z is needed beyond support on the joint image. -/
theorem Opposite.motion (h : Opposite L R) (w : Coupled p q μ s)
    (hz : ∀ x y, joint L R x y *ᵥ Z x y = Z x y)
    (hs : 0 < s) (hu : s ≤ 1/32) (ht : 1 ≤ t) (hk : 0 ≤ k) (hkt : k ≤ t) (hc : 0 ≤ c)
    (ha : smooth s L.M *ᵥ a = p.mean L.U) (hb : smooth s R.M *ᵥ b = q.mean R.U)
    (he : Feasible (smooth s L.M) (smooth s R.M) t k c (p.mean L.U) (q.mean R.U) a b C) :
    bill L R μ Z t C ≤ H t k c s*d L R μ Z+(t-k)*dIn L R μ Z ∧
      ∀ ξ, N₂ (C-ξ) ≤ (1+c)*(spread L R ξ/2) := by
  obtain ⟨u,v⟩ := displacement L R hc hs.le ha hb he
  exact ⟨collect hs hu ht hk hkt hc
    (h.aggregate w hz hs (by linarith) (by linarith) hk ha hb he)
    u (covered L R w hs.le Z) (total_nn L R),v⟩

end

/-! Dinur/paper/costmoving.tex, sec:moving. Specialize to measurements from costexpose.tex,
lem:exposed, for either the P law alone or the three-test mixture. -/
open scoped MatrixOrder Kronecker ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X Y A B ι κ J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A probability average of the cut projections is an effect. -/
private lemma average_effect (p : Draw X) (P : X → Lens A ι) :
    0 ≤ mix p.w (fun x => (P x).cut) ∧ mix p.w (fun x => (P x).cut) ≤ 1 := by
  let L : Family p ι :=
    ⟨fun x => (P x).cut,fun _ => 0,fun x => ⟨(P x).hermitian,(P x).twice⟩,
      fun _ => Matrix.mulVec_zero _⟩
  exact L.contraction

variable [Nonempty X] [Nonempty Y] {G : Game X Y A B} {price : J → Penalty}
  (S : Exposure G price ι κ) (p : Draw X) (q : Draw Y)

/-- Lift Alice's cuts and one-question vectors to the shared space. -/
def left : Family p (ι × κ) where
  P x := (S.P x).cut ⊗ₖ (1 : Op κ)
  U := S.u
  orth x := Orth.tensor ⟨(S.P x).hermitian,(S.P x).twice⟩ Orth.identity
  fixed := S.fix_u

/-- Lift Bob's cuts and one-question vectors to the shared space. -/
def right : Family q (ι × κ) where
  P y := (1 : Op ι) ⊗ₖ (S.Q y).cut
  U := S.v
  orth y := Orth.tensor Orth.identity ⟨(S.Q y).hermitian,(S.Q y).twice⟩
  fixed := S.fix_v

/-- The two lifted families commute across players. -/
lemma opposite : Opposite (left S p) (right S q) := by
  intro x y
  simp only [left,right,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- The joint cut is the same tensor product as in the exposure. -/
lemma product_eq (x : X) (y : Y) : joint (left S p) (right S q) x y = S.both x y := by
  simp only [joint,left,right,Exposure.both,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- Average Alice's cut before tensoring with the right identity. -/
lemma mean_left :
    (left S p).M = mix p.w (fun x => (S.P x).cut) ⊗ₖ (1 : Op κ) := by
  ext i j
  simp only [Family.M,mix,left,Matrix.sum_apply,Matrix.smul_apply,kroneckerMap_apply,
    Finset.sum_mul,smul_mul_assoc]

/-- Average Bob's cut before tensoring with the left identity. -/
lemma mean_right :
    (right S q).M = (1 : Op ι) ⊗ₖ mix q.w (fun y => (S.Q y).cut) := by
  ext i j
  simp only [Family.M,mix,right,Matrix.sum_apply,Matrix.smul_apply,kroneckerMap_apply,
    Finset.mul_sum,mul_smul_comm]

variable {p q} {μ : Draw (X × Y)} {s t k c : ℝ}

/-- Use the two marginal spectral frames to construct one feasible center. -/
lemma local_feasible (hs : 0 < s) (sc : Scalar t k c) :
    let L := left S p
    let R := right S q
    ∃ a b C, smooth s L.M *ᵥ a = p.mean L.U ∧ smooth s R.M *ᵥ b = q.mean R.U ∧
      Feasible (smooth s L.M) (smooth s R.M) t k c (p.mean L.U) (q.mean R.U) a b C := by
  obtain ⟨h₁,h₂⟩ := average_effect p S.P
  obtain ⟨h₃,h₄⟩ := average_effect q S.Q
  dsimp only
  rw [mean_left,mean_right]
  exact sc.product h₁ h₂ h₃ h₄ hs _ _

/-- Local measurements remain fixed while choosing the center C. -/
theorem motion (w : Coupled p q μ s)
    (hs : 0 < s) (hu : s ≤ 1/32) (ht : 1 ≤ t) (hk : 0 ≤ k) (hkt : k ≤ t)
    (hc : 0 ≤ c) (sc : Scalar t k c) :
    let L := left S p
    let R := right S q
    ∃ C, bill L R μ S.z t C ≤ H t k c s*d L R μ S.z+(t-k)*dIn L R μ S.z ∧
      ∀ ξ, N₂ (C-ξ) ≤ (1+c)*p.variation q S.u S.v ξ := by
  obtain ⟨a,b,C,h₁,h₂,h₃⟩ := local_feasible (p := p) (q := q) S hs sc
  have f (x y) : joint (left S p) (right S q) x y *ᵥ S.z x y = S.z x y := by
    rw [product_eq]
    exact S.fix_z ..
  exact ⟨C,(opposite S p q).motion w f hs hu ht hk hkt hc h₁ h₂ h₃⟩

end MIPStar.GapFormal.Moving
