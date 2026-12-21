import Connes.GapFormal.OffControl

/-! Dinur/paper/costpacked.tex, the comparison cost for changing the
side of an incoming readout (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

section
open Real

/-- Squared triangle inequality for the Hilbert–Schmidt norm. -/
lemma triangle (X Y : Matrix κ ι ℂ) :
    sqF (X+Y) ≤ (√(sqF X)+√(sqF Y))^2 := by
  rw [plus,add_sq,sq_sqrt (sqF_nn _),sq_sqrt (sqF_nn _)]
  linarith only [dot_bound X Y]

/-- Pay for a matrix by a comparison matrix and their difference. -/
lemma pay_diff (X Y : Matrix κ ι ℂ) :
    sqF X ≤ (√(sqF Y)+√(sqF (Y-X)))^2 := by
  rw [diff Y X,dot_sym Y,add_comm (sqF Y),← diff X Y]
  simpa only [add_comm Y,sub_add_cancel] using triangle Y (X-Y)

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Triangle inequality after summing over labels and averaging over draws. -/
lemma stack_triangle (p : Draw Z) {f g h : Z → A → ℝ}
    (hf : ∀ z i, 0 ≤ f z i) (hg : ∀ z i, 0 ≤ g z i)
    (hu : ∀ z i, h z i ≤ (√(f z i)+√(g z i))^2) :
    √(p.E (fun z => ∑ i, h z i)) ≤
      √(p.E (fun z => ∑ i, f z i))+√(p.E (fun z => ∑ i, g z i)) := by
  apply p.triangle (fun z => sum_nonneg fun i _ => hf z i)
    (fun z => sum_nonneg fun i _ => hg z i)
  intro z
  exact (sqrt_le_iff.mp (sum_triangle (hf z) (hg z) (hu z))).2

variable [DecidableEq ι] [DecidableEq κ]
  (D : Projectors A κ) (C : Projectors A ι) (Y : Matrix κ ι ℂ)

/-- The cross pairing of opposite projections is their matching energy. -/
lemma read_product (a : A) :
    dot (D.E a*Y) (Y*C.E a) = sqF (D.E a*Y*C.E a) := by
  rw [dot,square_right (orth C a),cycle]
  simp only [conjTranspose_mul,BridgePath.proj_star,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Yᴴ (D.E a) (D.E a),D.proj]

/-- The sum of squared readout discrepancies equals twice the disagreement mass. -/
theorem read_difference :
    ∑ a, sqF (D.E a*Y-Y*C.E a) = 2*wrong D C Y := by
  simp only [diff,read_product,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    resolve_l,resolve_r,wrong]
  ring

/-- Move the incoming readout across the state at the cost of twice the mismatch under the root. -/
theorem incoming_change (R : A → Op ι) (hr : ∀ a, Orth (R a)) :
    √(∑ a, sqF (Y*C.E a*R a)) ≤ √(∑ a, sqF (D.E a*Y*R a))+√(2*wrong D C Y) := by
  rw [← read_difference]
  refine sum_triangle (fun a => sqF_nn _) (fun a => sqF_nn _) ?_
  intro a
  have h := pay_diff (Y*C.E a*R a) (D.E a*Y*R a)
  rw [← Matrix.sub_mul] at h
  refine h.trans ?_
  gcongr
  exact proj_right (hr a) _

end

/-! Dinur/paper/costpacked.tex, grouping the array after replacing
its second fine projector by the measured summary (sec:packed). -/
section
open Connes.Dinur.BridgePath

variable {P A : Type} [Fintype P] [Fintype A] [DecidableEq A] [DecidableEq ι]
  (C : Projectors P ι) (f : P → A)
open Real

/-- Expand a coarse array of energies using its fine outcomes. -/
lemma group_array (X : A → Matrix ι κ ℂ) :
    ∑ a, sqF ((coarse C f).E a*X a) = ∑ p, sqF (C.E p*X (f p)) := by
  simp only [coarse,group_l]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (f p)]
  · rw [if_pos rfl]
  · intro a _ ha
    rw [if_neg (Ne.symm ha)]
  · simp

variable (X : Op ι) (R : A → Op ι)

/-- Read the diagonal energy array from the pinched matrix and coarse labels. -/
theorem diagonal_array :
    ∑ a, sqF (pinch C X*(coarse C f).E a*R a) =
    ∑ p, sqF (C.E p*X*C.E p*R (f p)) := by
  have e := group_array C f (fun a => pinch C X*(coarse C f).E a*R a)
  simp only [← Matrix.mul_assoc,pinch_left] at e
  have h (p) : C.E p*X*C.E p*(coarse C f).E (f p) = C.E p*X*C.E p := by
    rw [Matrix.mul_assoc _ (C.E p),fine_coarse,if_pos rfl]
  have hr (a) : (coarse C f).E a*pinch C X*(coarse C f).E a =
      pinch C X*(coarse C f).E a := coarse_fix C X f a
  simpa only [hr,h] using e

/-- Reinsert the surviving off-diagonal blocks only. -/
theorem change_fine (hr : ∀ a, Orth (R a)) :
    √(∑ p, sqF (C.E p*X*C.E p*R (f p))) ≤
    √(∑ a, sqF (X*(coarse C f).E a*R a))+√(∑ a, sqF (tile C f (off C X) a)) := by
  rw [← diagonal_array C f X R]
  refine sum_triangle (fun a => sqF_nn _) (fun a => sqF_nn _) ?_
  intro a
  rw [← coarse_fix C X f a]
  have e := pay_diff (tile C f (pinch C X) a*R a) (tile C f X a*R a)
  rw [← Matrix.sub_mul,show tile C f X a - tile C f (pinch C X) a =
    tile C f (off C X) a by rw [tile,tile,tile,off,Matrix.mul_sub,Matrix.sub_mul]] at e
  refine e.trans ?_
  gcongr
  · rw [tile,Matrix.mul_assoc (coarse C f |>.E a),Matrix.mul_assoc (coarse C f |>.E a)]
    exact proj_left (orth _ _) _
  · exact proj_right (hr a) _

variable [DecidableEq κ] {Y : Matrix κ ι ℂ}

/-- Bound the return to the original readout using its mismatch and surviving off-diagonal blocks. -/
theorem Polar.return_cost (p : Polar Y) (hr : ∀ a, Orth (R a))
    (D : Projectors A κ) :
    √(∑ i, sqF (C.E i*p.X*C.E i*R (f i))) ≤
    (√(∑ a, sqF (D.E a*Y*R a))+√(2*wrong D (coarse C f) Y))+
    √(∑ a, sqF (tile C f (off C p.X) a)) := by
  refine (change_fine C f p.X R hr).trans (add_le_add_left ?_ _)
  simp only [Matrix.mul_assoc p.X,p.remove]
  simp only [← Matrix.mul_assoc]
  exact incoming_change D (coarse C f) Y R hr

end

/-! Dinur/paper/costpacked.tex. Keep the hidden incoming projector
fixed when averaging the measurement change (sec:packed). -/
open Real

section
variable {Z : Type} [Fintype Z]

/-- The mean of square roots is bounded by the square root of the mean. -/
lemma mean_root (μ : Draw Z) (v : Z → ℝ) (h : ∀ z, 0 ≤ v z) :
    μ.E (fun z => √(v z)) ≤ √(μ.E v) := by
  have e := μ.cs h (fun _ => zero_le_one) (h:=fun z => √(v z))
    (fun _ => by rw [sqrt_one,mul_one])
  rwa [μ.const,sqrt_one,mul_one] at e

/-- Average a pointwise three-root upper bound on a constant. -/
lemma constant_root (μ : Draw Z) (u v w : Z → ℝ) (c : ℝ)
    (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (hw : ∀ z, 0 ≤ w z)
    (h : ∀ z, c ≤ √(u z)+√(v z)+√(w z)) :
    c ≤ √(μ.E u)+√(μ.E v)+√(μ.E w) := by
  have e := μ.mono h
  rw [μ.const,μ.add,μ.add] at e
  exact e.trans (add_le_add (add_le_add (mean_root μ u hu) (mean_root μ v hv))
    (mean_root μ w hw))

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
  [DecidableEq ι] [DecidableEq κ] {μ : Draw Z} {f : Z → P → A} {δ : ℝ}
  (C : Projectors P ι) (Y : Matrix κ ι ℂ) (D : Z → Projectors A κ)

/-- Mean mass on mismatched answers. -/
def lost (μ : Draw Z) (f : Z → P → A) :=
  μ.E fun z => wrong (D z) (coarse C (f z)) Y

/-- Incoming weighted sum before any change of state. -/
def prior (μ : Draw Z) (U : Z → A → Op ι) :=
  μ.E fun z => ∑ a, sqF ((D z).E a*Y*U z a)

omit [DecidableEq P] in
/-- The expected mismatch loss is nonnegative. -/
theorem lost_nn : 0 ≤ lost C Y D μ f :=
  μ.nn fun _ => wrong_nn _ _ _

/-- Control the fixed incoming readout by prior error, mismatch and the surviving off-diagonal
cost. -/
theorem Collision.return_mean {T : P → Op ι} {U : Z → A → Op ι}
    (hc : Collision μ f δ) (hd : 0 ≤ δ)
    (hu : ∀ z a, Orth (U z a)) (he : ∀ z i, U z (f z i) = T i) :
    √(∑ i, sqF (C.E i*(polar Y).X*C.E i*T i)) ≤
      √(prior Y D μ U)+√(2*lost C Y D μ f)+√(δ*sqF (off C (polar Y).X)) := by
  let p := polar Y
  have h := hc.omitted C (off C p.X) hd
  rw [off_id] at h
  unfold prior lost
  rw [← μ.scale]
  refine le_trans ?_ (add_le_add_right (sqrt_le_sqrt h) _)
  apply constant_root μ _ _ _ _ (fun z => sum_nonneg fun a _ => sqF_nn _)
    (fun z => mul_nonneg (by norm_num) (wrong_nn _ _ _))
    (fun z => sum_nonneg fun a _ => sqF_nn _)
  intro z
  simpa only [he] using p.return_cost C (f z) (U z) (hu z) (D z)

end

/-! Dinur/paper/costpacked.tex, conditioning before sampling the
challenge. The right projection can depend on that challenge (sec:packed). -/
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)

section

omit [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] [DecidableEq ι] in
/-- Root test against an incoming disagreement projector. -/
def OneHit (μ : Draw Z) (f : Z → P → A) (R : Z → A → Op ι) (T : P → Op ι)
    (δ : ℝ) : Prop :=
  ∀ p {τ : Type} [Fintype τ] (Y : Matrix τ ι ℂ),
    μ.E (fun z => sqF (Y*R z (f z p))) ≤ δ*sqF (Y*T p)

variable {R : Z → A → Op ι} {T : P → Op ι} (hd : 0 ≤ δ)
  (ht : ∀ i, Orth (T i)) (e : OneHit μ f R T δ)
include hd ht e

omit [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] in
/-- The one-hit condition implies the required rarity of each reported event. -/
theorem OneHit.rare (hr : ∀ z a, Orth (R z a)) : Rare μ f R δ := by
  intro i Y
  have h := (e i Yᴴ).trans (mul_le_mul_of_nonneg_left (proj_right (ht i) _) hd)
  rw [adj] at h
  refine le_trans ?_ h
  apply μ.mono
  intro z
  rw [← adj (R z (f z i)*Y),conjTranspose_mul,(hr _ _).star]

omit [DecidableEq P] [Fintype A] [DecidableEq A] in
/-- Omitting the opposite readout leaves at most the rare-event fraction of the energy. -/
theorem OneHit.omitted (Y : Matrix κ ι ℂ) :
    μ.E (fun z => ∑ i, sqF (Y*C.E i*R z (f z i))) ≤ δ*sqF Y := by
  rw [μ.sum]
  conv_rhs => rhs; rw [← resolve_r C Y]
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ =>
    (e i (Y*C.E i)).trans (mul_le_mul_of_nonneg_left (proj_right (ht i) _) hd)

variable [DecidableEq κ] (D : Z × H → Projectors (A × B) κ)

/-- Measured energy after grouping by both reports and imposing the challenge-dependent test. -/
def corrected (C : Projectors P ι) (D : Z × H → Projectors (A × B) κ)
    (f : Z → P → A) (g : H → P → B) (R : Z → A → Op ι)
    (Y : Matrix κ ι ℂ) (z : Z × H) :=
  ∑ a : A × B, sqF ((D z).E a*Y*(coarse C (jointLabel f g z)).E a*R z.1 a.1)

/-- The off-diagonal cost is controlled by the root allowance and the joint collision term. -/
theorem OneHit.off_cost (Y : Matrix κ ι ℂ) (hf : Collision μ f δ)
    (hg : Collision ν g χ) (hc : 0 ≤ χ) (hr : ∀ z a, Orth (R z a)) :
    (μ.product ν).E (corrected C D f g R Y) ≤ (δ+2*√(χ*δ))*sqF Y := by
  rw [add_mul]
  exact (coherent C Y hf hg hd hc hr (e.rare hd ht hr) D).trans
    (add_le_add_left (e.omitted C hd ht Y) _)

omit hd ht [DecidableEq P] in
/-- Charge the pinched contribution to incoming projections with the root probability factor. -/
theorem OneHit.diag_cost {Y : Matrix κ ι ℂ} (p : Polar Y) (ν : Draw H) (g : H → P → B) :
    (μ.product ν).E (corrected C D f g R (p.V*pinch C p.X)) ≤
      δ*∑ i, sqF (C.E i*p.X*C.E i*T i) := by
  have hl (z : Z × H) : corrected C D f g R (p.V*pinch C p.X) z ≤
      ∑ i, sqF (C.E i*p.X*C.E i*R z.1 (f z.1 i)) := by
    let U := fun a : A × B => R z.1 a.1
    rw [show (∑ i, sqF (C.E i*p.X*C.E i*R z.1 (f z.1 i))) =
      ∑ a, sqF (pinch C p.X*(coarse C (jointLabel f g z)).E a*U a) from
      (diagonal_array C (jointLabel f g z) p.X U).symm]
    unfold corrected
    refine sum_le_sum fun a _ => ?_
    simp only [Matrix.mul_assoc,U]
    exact (proj_left (orth (D z) a) _).trans (left p.contract _)
  refine ((μ.product ν).mono hl).trans ?_
  rw [Draw.product_E]
  simp only [Draw.const,μ.sum,Finset.mul_sum]
  exact sum_le_sum fun i _ => e i _

end

/-! Dinur/paper/costcoherent.tex eq:coherentcost with the refined
constant of costpacked.tex eq:packedprice. -/
variable [DecidableEq κ] (D : Z × H → Projectors (A × B) κ)
  {R : Z → A → Op ι} {T : P → Op ι}

omit [DecidableEq P] in
/-- The averaged corrected norm is subadditive in the input matrix. -/
lemma corrected_sum (f : Z → P → A) (g : H → P → B) (μ : Draw Z) (ν : Draw H)
    (R : Z → A → Op ι) (Y Y₁ Y₂ : Matrix κ ι ℂ) (e : Y₁+Y₂=Y) :
    √((μ.product ν).E (corrected C D f g R Y)) ≤
    √((μ.product ν).E (corrected C D f g R Y₁))+
    √((μ.product ν).E (corrected C D f g R Y₂)) := by
  unfold corrected
  refine stack_triangle _ (fun z a => sqF_nn _) (fun z a => sqF_nn _) ?_
  intro z a
  rw [← e,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul]
  exact triangle _ _

/-- Separate the pinched and off-diagonal parts of the polar factor in the corrected cost. -/
theorem OneHit.split_cost (Y : Matrix κ ι ℂ) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) (hr : ∀ z a, Orth (R z a)) (ht : ∀ i, Orth (T i))
    (e : OneHit μ f R T δ) :
    √((μ.product ν).E (corrected C D f g R Y)) ≤
    √δ*√(∑ i, sqF (C.E i*(polar Y).X*C.E i*T i))+
    √(δ+2*√(χ*δ))*√(sqF (off C (polar Y).X)) := by
  let p := polar Y
  have ha : p.V*pinch C p.X+p.V*off C p.X=Y := by
    rw [← Matrix.mul_add,off,add_comm,sub_add_cancel,p.factor]
  have hb := e.off_cost C hd ht D (p.V*off C p.X) hf hg hc hr
  have he := hb.trans (mul_le_mul_of_nonneg_left (left p.contract _) (by positivity))
  rw [← sqrt_mul hd,← sqrt_mul (by positivity : 0 ≤ δ+2*√(χ*δ))]
  refine (corrected_sum C D f g μ ν R Y _ _ ha).trans ?_
  exact add_le_add (sqrt_le_sqrt (e.diag_cost C D p ν g)) (sqrt_le_sqrt he)

/-- The omitted part is paid for by the actual measured discrepancy. Additional public fields in
the joint comparison can only improve it. -/
theorem Collision.drop_cost (Y : Matrix κ ι ℂ)
    (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : δ ≤ 1) (hc : 0 ≤ χ) (hc' : χ < 1) :
    √(sqF (off C (polar Y).X)) ≤
      √(2/(1-χ))*√(lost C Y D (μ.product ν) (jointLabel f g)) := by
  have he : Collision (μ.product ν) (jointLabel f g) χ :=
    fun i j hij => (hf.product hg hc i j hij).trans (mul_le_of_le_one_right hc hd)
  have h := he.controls Y C D hc
  have ht := sub_pos.mpr hc'
  rw [← sqrt_mul (by positivity : 0 ≤ 2/(1-χ)),div_mul_eq_mul_div]
  exact sqrt_le_sqrt ((le_div_iff₀' ht).mpr h)

end MIPStar.GapFormal.HS
