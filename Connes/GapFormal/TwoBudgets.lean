import Connes.GapFormal.ApplyMotion
import Connes.Dinur.BridgeWalsh.Cell

/-! Dinur/paper/costprices.tex, eq:Hlocal. A two-price transfer for any
event measurable on the local answers, with only the projected cross term. -/
noncomputable section

namespace MIPStar.GapFormal.Moving

section
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset

section
open scoped MatrixOrder Kronecker ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1000000

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

/-- Cost on changing the vector. The displacement itself need not be in the image. The original
event vector is in the image by commutation. -/
theorem projected_event {R J : Op ι} (hr : Orth R) (hj : Orth J)
    (he : R*J = J*R) {z : ι → ℂ} (hz : R *ᵥ z = z) {t : ℝ} (ht : 1 < t)
    (C : ι → ℂ) : N₂ (J *ᵥ C) ≤ (1+1/(t-1))*N₂ (J *ᵥ z)+weight t R (z-C) := by
  have h₀ : R *ᵥ (J *ᵥ z) = J *ᵥ z := by rw [mulVec_mulVec,he,← mulVec_mulVec,hz]
  have h₁ := ip_young (J *ᵥ z) (J *ᵥ (R *ᵥ (z-C))) (-(t-1))
  rw [mulVec_mulVec,← he,← mulVec_mulVec,hr.reduce _ _ h₀] at h₁
  have h₂ := hj.contract (z-C)
  have h₃ := hj.contract (R *ᵥ (z-C))
  rw [mulVec_mulVec,← he,← mulVec_mulVec] at h₃
  have h₄ : (1+1/(t-1))*(t-1) = t := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ (sub_pos.mpr ht).ne',sub_add_cancel]
  have heq : N₂ (J *ᵥ C) = N₂ (J *ᵥ z)+N₂ (J *ᵥ (z-C)) -
      2*ip (J *ᵥ z) (J *ᵥ (z-C)) := by rw [← sq_sub,mulVec_sub,sub_sub_cancel]
  rw [heq,weight]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ht)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr ht).le,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (t-1)),
    congrArg (fun r => r*N₂ (J *ᵥ z)) h₄]

variable [DecidableEq ι] [DecidableEq κ] (P : Lens A ι) (Q : Lens B κ) (bad : A → B → Bool)

/-- Joint projection of the losing event in a projective measurement. -/
def losing : Op (ι × κ) :=
  select (BridgeWalsh.product P.toProjectors Q.toProjectors) (fun i => bad i.1 i.2)

/-- Summing the rejecting outcomes gives an orthogonal projection. -/
lemma losing_orth : Orth (losing P Q bad) := ⟨select_star ..,select_proj ..⟩

/-- The rejection projection commutes with the joint cut. -/
lemma losing_comm :
    (P.cut ⊗ₖ Q.cut)*losing P Q bad = losing P Q bad*(P.cut ⊗ₖ Q.cut) := by
  unfold losing select
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp only [BridgeWalsh.product,← mul_kronecker_mul,P.commute,Q.commute]
  · rw [Matrix.mul_zero,Matrix.zero_mul]

/-- Projected energy is exactly the rejection probability on the given vector. -/
lemma losing_eq (u : ι × κ → ℂ) :
    N₂ (losing P Q bad *ᵥ u) = event u P.toProjectors Q.toProjectors bad := by
  rw [(losing_orth P Q bad).energy]
  simp only [ip,losing,select,Fintype.sum_prod_type,event,sum_mulVec,dotProduct_sum,
    Complex.re_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by split; rfl; simp

variable {X Y J : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : J → Penalty} (S : Exposure G price ι κ)

/-- Rejection mass on a common vector, before averaging. -/
def rejectAt (C : ι × κ → ℂ) (x : X) (y : Y) :=
  event C (S.P x).toProjectors (S.Q y).toProjectors (reject G x y)

/-- Transfer rejection to the center by paying the weighted vector displacement. -/
theorem loss_change (x : X) (y : Y) {t : ℝ} (ht : 1 < t) (C : ι × κ → ℂ) :
    rejectAt S C x y ≤ (1+1/(t-1))*Signal.loss S x y +
      weight t (S.both x y) (S.z x y-C) := by
  have h := projected_event (S.orth x y)
    (losing_orth (S.P x) (S.Q y) (reject G x y)) (losing_comm ..) (S.fix_z x y) ht C
  simpa only [losing_eq] using h

end

/-! Dinur/paper/costmoving.tex, eq:mixroot and preceding information
price. Return to the actual charged binary verifier on the chosen center. -/
open scoped ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000

variable {J : Type} {price : J → Penalty} {x y T s t k c : ℝ}

/-- One of the requested image prices covers the two costs. The weights of the two displacements
may be rounded upwards independently. -/
def Funds (price : J → Penalty) (x y T : ℝ) : Prop :=
  ∃ i, x ≤ (price i).b ∧ (price i).a ≤ T ∧ 0 ≤ y ∧ (price i).fee*y ≤ 1

/-- Apply an available price to the full and projected costs. -/
lemma Funds.use {d i D : ℝ} (h : Funds price x y T) (b : Cost price d i D) (hd : 0 ≤ d) :
    x*d+y*i ≤ T*D := by
  obtain ⟨j,hx,ht,hy,hf⟩ := h
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hx hd) _).trans
    ((b.joint j y hy hf).trans (mul_le_mul_of_nonneg_right ht (hd.trans b.full)))

/-- Facts needed for the price of a conditional law with correlation s. -/
structure Rate (price : J → Penalty) (t k c s T : ℝ) : Prop where
  sPos : 0 < s
  sSmall : s ≤ 1/32
  tPos : 1 < t
  kPos : 0 ≤ k
  kLe : k ≤ t
  cPos : 0 ≤ c
  scalar : Scalar t k c
  cost : Funds price (H t k c s) (t-k) T

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}

/-- A convenient curried expectation under a joint draw. -/
def E₂ (μ : Draw (X × Y)) (f : X → Y → ℝ) := μ.E fun z => f z.1 z.2

/-- Pay for the average weighted change using the mean entropy charge. -/
lemma pay (h : Rate price t k c s T) (p : Draw X) (q : Draw Y) (μ : Draw (X × Y)) :
    let L := left S p
    let R := right S q
    H t k c s*d L R μ S.z+(t-k)*dIn L R μ S.z ≤ T*E₂ μ S.D := by
  simp only [d,dIn,E₂,← μ.scale,← μ.add]
  apply μ.mono
  intro z
  rw [inside,product_eq]
  exact h.cost.use (S.cost z.1 z.2) (add_nonneg (sq_nonnegative _) (sq_nonnegative _))

/-- Both conditional laws use the same measurements. Only the center is allowed to depend on the
law and on the chosen slope. -/
theorem Rate.apply (h : Rate price t k c s T) (w : Coupled p q μ s) :
    ∃ C, E₂ μ (rejectAt S C) ≤ (1+1/(t-1))*E₂ μ (Signal.loss S)+T*E₂ μ S.D ∧
      ∀ ξ, N₂ (C-ξ) ≤ (1+c)*p.variation q S.u S.v ξ := by
  obtain ⟨C,hC,hξ⟩ := motion S w h.sPos h.sSmall h.tPos.le h.kPos h.kLe h.cPos h.scalar
  refine ⟨C,?_,hξ⟩
  have e := μ.mono fun z => loss_change S z.1 z.2 h.tPos C
  rw [μ.add,μ.scale] at e
  have h' := hC.trans (pay S h p q μ)
  simp only [bill,product_eq] at h'
  exact e.trans (add_le_add_right h' _)

/-- With zero displacement the P-only bound holds at the ordinary midpoint. -/
theorem Rate.fixed (h : Rate price t k 0 s T) (w : Coupled p q μ s) :
    E₂ μ (rejectAt S (p.center q S.u S.v)) ≤
      (1+1/(t-1))*E₂ μ (Signal.loss S)+T*E₂ μ S.D := by
  let L := left S p
  let R := right S q
  obtain ⟨a,b,V,ha,hb,hV⟩ := local_feasible (p := p) (q := q) S h.sPos h.scalar
  have hc : V = center L R := by
    have e := hV.2
    rw [zero_mul] at e
    change N₂ (V-center L R) ≤ 0 at e
    exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
      ((dot_sq _).trans (by rw [le_antisymm e (sq_nonnegative _)]; simp)))
  have f (x y) : joint L R x y *ᵥ S.z x y = S.z x y := by
    rw [product_eq]
    exact S.fix_z ..
  have he := (opposite S p q).motion w f h.sPos h.sSmall h.tPos.le h.kPos h.kLe h.cPos ha hb hV
  have h' := he.1.trans (pay S h p q μ)
  rw [hc] at h'
  simp only [bill,product_eq] at h'
  have e := μ.mono fun z => loss_change S z.1 z.2 h.tPos (center L R)
  rw [μ.add,μ.scale] at e
  exact e.trans (add_le_add_right h' _)

end

/-! Dinur/paper/costmoving.tex and costprices.tex. Certify the logarithmic
image prices using rational lower bounds for the exponential (sec:moving). -/
open Image Real Finset
set_option maxHeartbeats 1500000

/-- One penalty covers x units of full and y units of projected movement. -/
structure Charge (x y T : ℝ) : Prop where
  pos : 0 < x
  cost : x < T
  projected : 0 < y
  fee : (T * log (T/(T-x))-x)*y ≤ x^2

namespace Charge
variable {x y T : ℝ}

/-- An exponential partial sum, for exact arithmetic including the endpoints. -/
def partialExp (e : ℝ) (n : ℕ) := ∑ i ∈ range n, e^i / (i.factorial : ℝ)

/-- e may be rounded down. No floating-point calculation enters the proof. -/
theorem check (e : ℝ) (n : ℕ) (hx : 0 < x) (hy : 0 < y) (hT : x < T)
    (he : 0 ≤ e) (hu : (T*e-x)*y ≤ x^2)
    (hl : T ≤ (T-x)*partialExp e n) : Charge x y T := by
  have h₁ := sub_pos.mpr hT
  have h₂ := hx.trans hT
  have h : log (T/(T-x)) ≤ e := by
    rw [log_le_iff_le_exp (by positivity)]
    exact ((div_le_iff₀' h₁).mpr hl).trans (sum_le_exp_of_nonneg he n)
  exact ⟨hx,hT,hy,(mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left h h₂.le) (le_refl x)) hy.le).trans hu⟩

/-- Turn a certified scalar charge into a penalty at one spectral node. -/
def node (h : Charge x y T) : Penalty := ⟨T,x,h.pos.le,h.cost⟩

/-- A certified penalty in the simultaneous price family pays the required costs. -/
theorem funds {J : Type} {price : J → Penalty} (h : Charge x y T)
    (hm : h.node ∈ Set.range price) : Funds price x y T := by
  obtain ⟨i,hi⟩ := hm
  refine ⟨i,?_⟩
  rw [hi]
  refine ⟨le_rfl,le_rfl,h.projected.le,?_⟩
  simp only [node,Penalty.fee,if_neg h.pos.ne',div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos h.pos _)).mpr ((by rw [one_mul]; exact h.fee))

end Charge

/-- Bound the square of a two-root sum by a certified scalar ceiling. -/
lemma sum_root_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 ≤ z-x-y) (e : 4*x*y ≤ (z-x-y)^2) : (√x+√y)^2 ≤ z := by
  have he : 2*√x*√y ≤ z-x-y := by
    apply le_of_sq_le_sq _ h
    rw [mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hy]
    linarith only [e]
  rw [add_sq,sq_sqrt hx,sq_sqrt hy]
  linarith only [he]

end MIPStar.GapFormal.Moving

/-! Dinur/paper/costterminal.tex, eq:checkprice. The elementary norm
calculations for combining the two root bounds. -/
namespace MIPStar.GapFormal.Signal.Allocation
open Real
set_option maxHeartbeats 900000

variable {x y a b c d k u v : ℝ}

/-- Cauchy for two independently scaled inputs, including zero inputs. -/
lemma scaled_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : x^2 ≤ a*c) (g : y^2 ≤ b*d) :
    (x+y)^2 ≤ (a+b)*(c+d) := by
  have s : 2*x*y ≤ b*c+a*d := by
    apply le_of_sq_le_sq _ (by positivity)
    have e := mul_le_mul h g (sq_nonneg y) (mul_nonneg ha hc)
    linarith only [e,sq_nonneg (b*c-a*d)]
  linarith only [h,g,s]

/-- Bound the square of a scaled root at a positive allocation. -/
lemma scale_root (k : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    (k*√c)^2 ≤ k^2/a*(a*c) := by
  rw [mul_pow,sq_sqrt hc,← mul_assoc,div_mul_cancel₀ _ ha.ne']

end MIPStar.GapFormal.Signal.Allocation
