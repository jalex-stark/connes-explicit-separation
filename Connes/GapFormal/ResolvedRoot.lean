import Connes.GapFormal.TiledCost
import Connes.GapFormal.Tuned

/-! Dinur/paper/costpacked.tex eq:packedprice, costcoherent.tex
eq:shortprefix and costdirect.tex eq:Efull. Retain the joint
collision and root factor throughout. -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1400000

namespace W

/-- Off-diagonal multiplier after absorbing the hash collision probability. -/
def off := √(2/(1-collision))
/-- Joint root and hash displacement price at one prefix. -/
def packed := √rootError*(√2+√(collision*rootError)*off)+
  off*√(rootError+2*√(collision*rootError))

/-- The combined packed displacement fits the rational prefix allowance. -/
theorem packed_le : packed ≤ prefixFee := by
  have h : √rootError ≤ 913490573/62500000000 := by
    apply sqrt_le_iff.mpr
    norm_num [rootError]
  have h₁ : off ≤ 283396763373/200000000000 := by
    apply sqrt_le_iff.mpr
    norm_num [collision]
  have h₂ : √(collision*rootError) ≤ 913490573/1000000000000 := by
    apply sqrt_le_iff.mpr
    norm_num [collision,rootError]
  have h₃ : √(rootError+2*√(collision*rootError)) ≤ 9034609439/200000000000 := by
    refine (sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left h₂
      (by norm_num : (0:ℝ) ≤ 2)) rootError)).trans ?_
    apply sqrt_le_iff.mpr
    norm_num [rootError]
  have ho : 0 ≤ off := sqrt_nonneg _
  unfold packed
  apply le_trans (b:=913490573/62500000000*
    (14142135623731/10000000000000+913490573/1000000000000*(283396763373/200000000000))+
    283396763373/200000000000*(9034609439/200000000000))
  · gcongr
    exact rootTwo
  · norm_num [prefixFee]

/-- Eighteen root contributions fit the feedback coefficient. -/
lemma feedback_bound : √18*√rootError ≤ feedback := by
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 18),sqrt_le_iff]
  exact ⟨shares.2.2.1,shares.2.2.2⟩

end W

variable {t : Tariff} {f : Fees t} (g : Tuning f)
include g

/-- Convert one RMS bound on the uniform stage to the correction root on the full prompts. No
independence between the stages is used. -/
theorem Tuning.corrections {x R : ℝ} (hr : 0 ≤ R) :
    √18*(√(f.TK*x)+W.packed*√(f.TK*x)+
      √(1256/1000*W.rootError*x)+√W.rootError*R) ≤
      √(t.TC*x)+W.feedback*R := by
  have hc := t.pos.2.2.2.2.2.2.1
  have ht := (f.short.funds.pos.trans f.short.funds.cost).le
  have he := mul_le_mul_of_nonneg_right W.packed_le (sqrt_nonneg (f.TK*x))
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right he (√(f.TK*x))) (√(1256/1000*W.rootError*x)))
    (sqrt_nonneg 18)
  have h₂ := mul_le_mul_of_nonneg_right W.feedback_bound hr
  have h₃ := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le
    (show (√18*(√f.TK+W.prefixFee*√f.TK+√(1256/1000*W.rootError)))^2 ≤ t.TC by
      rw [mul_pow,sq_sqrt (by norm_num)]
      exact g.prefixPrice)) (sqrt_nonneg x)
  have hd : 0 ≤ 1256/1000*W.rootError := by norm_num [W.rootError]
  rw [mul_add,← mul_assoc _ _ R]
  apply add_le_add _ h₂
  refine h₁.trans ?_
  rw [sqrt_mul ht,sqrt_mul hd,sqrt_mul hc]
  exact le_trans (le_of_eq (by ring)) h₃

end MIPStar.GapFormal.ScalePrice

/-! Dinur/paper/costpacked.tex eq:packedprice, applied to the actual
pair of measurements. All three fields of the comparison are retained. -/
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

section
open Real ScalePrice

variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)
variable [DecidableEq κ] (D : Z × H → Projectors (A × B) κ)
  {R : Z → A → Op ι} {T : P → Op ι}

/-- Collect the final two square-root terms in the packed estimate. -/
private lemma finish_cost {y a m b η : ℝ}
    (h : y ≤ √W.rootError*a+√(W.rootError+2*√(W.collision*W.rootError))*b)
    (h₁ : a ≤ m+√(2*η)+√(W.collision*W.rootError)*b)
    (h₂ : b ≤ W.off*√η) :
    y ≤ √W.rootError*m+W.packed*√η := by
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h₁
  refine h.trans (le_trans (b:=√W.rootError*
    (m+√2*√η+√(W.collision*W.rootError)*(W.off*√η))+
    √(W.rootError+2*√(W.collision*W.rootError))*(W.off*√η)) ?_ ?_)
  · refine add_le_add (mul_le_mul_of_nonneg_left (h₁.trans ?_) (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _))
    exact add_le_add_right (mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _)) _
  · unfold W.packed
    exact le_of_eq (by ring)

/-- Eq:coherentcost with the packed price. The vector on the prefix side is fixed before the
challenge and the hash. The full measurement may vary with both. -/
theorem OneHit.packed (Y : Matrix κ ι ℂ) (hf : Collision μ f W.rootError)
    (hg : Collision ν g W.collision) (hr : ∀ z a, Orth (R z a))
    {U : Z × H → A × B → Op ι} (hu : ∀ z a, Orth (U z a))
    (he : ∀ z i, U z (jointLabel f g z i) = T i) (ht : ∀ i, Orth (T i))
    (e : OneHit μ f R T W.rootError) :
    √((μ.product ν).E (corrected C D f g R Y)) ≤
    √W.rootError*√(prior Y D (μ.product ν) U)+
    W.packed*√(lost C Y D (μ.product ν) (jointLabel f g)) := by
  have hd : 0 ≤ W.rootError := by norm_num [W.rootError]
  have hc : 0 ≤ W.collision := by norm_num [W.collision]
  have h := e.split_cost C D Y hf hg hd hc hr ht
  have h₁ := (hf.product hg hc).return_mean C Y D (mul_nonneg hc hd) hu he
  rw [sqrt_mul (mul_nonneg hc hd)] at h₁
  have h₂ := hf.drop_cost C D Y hg (by norm_num [W.rootError]) hc
    (by norm_num [W.collision])
  exact finish_cost h h₁ h₂

end

/-! Dinur/paper/costpacked.tex. Resolve along the successful decoder
outcomes before testing for a root (sec:packed). -/
variable {G A Z P : Type} [Fintype G] [Fintype Z] [DecidableEq ι]
  (K : Projectors G ι) {μ : Draw Z} {δ : ℝ}

/-- Selecting a subset of projective outcomes gives an orthogonal projection. -/
lemma choose_orth (q : G → Bool) : Orth (BridgeWalsh.select K q) :=
  ⟨select_star K q,select_proj K q⟩

/-- Compute selected energy by summing the energies of its chosen outcomes. -/
theorem resolve_selected (Y : Matrix κ ι ℂ) (q : G → Bool) :
    sqF (Y*BridgeWalsh.select K q) =
    ∑ u, if q u then sqF (Y*K.E u) else 0 := by
  rw [← resolve_r K (Y*BridgeWalsh.select K q)]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_assoc,select_apply]
  split <;> simp [sqF,dot,tr]

omit [DecidableEq ι] in
/-- Bound a conditional hit by its probability times the enabling event's weight. -/
lemma conditional_hit {a : Bool} {b : Z → Bool}
    (hab : ∀ z, b z → a) (h : a → μ.E (fun z => if b z then 1 else 0) ≤ δ)
    {v : ℝ} (hv : 0 ≤ v) :
    μ.E (fun z => if b z then v else 0) ≤ δ*(if a then v else 0) := by
  by_cases ha : a
  · rw [if_pos ha]
    have he := mul_le_mul_of_nonneg_right (h ha) hv
    rw [← μ.scale'] at he
    simpa only [ite_mul,one_mul,zero_mul] using he
  · simp only [if_neg ha,if_neg (mt (hab _) ha),μ.const,mul_zero,le_refl]

/-- The success test and the decoder measurement are both fixed before drawing the challenge. The
root event refines success. -/
theorem selected_root (f : Z → P → A) (b : Z → A → G → Bool)
    (a : P → G → Bool) (sub : ∀ i w z, b z (f z i) w → a i w)
    (h : ∀ i w, a i w → μ.E (fun z => if b z (f z i) w then 1 else 0) ≤ δ) :
    OneHit μ f (fun z j => BridgeWalsh.select K (b z j))
      (fun i => BridgeWalsh.select K (a i)) δ := by
  intro i τ _ Y
  simp only [resolve_selected,μ.sum,Finset.mul_sum]
  exact sum_le_sum fun w _ => conditional_hit (sub i w) (h i w) (sqF_nn _)

end MIPStar.GapFormal.HS
