import Connes.HalfGap.Base
import Connes.HalfGap.Game.Lifts
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.RawStop
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.TraceRates
import Connes.HalfGap.Lemmas.WideCoarse

/-! Raw rank comparison at the paired decoder rate. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide.Fine
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "Lns" => (Draw.uniform (V F × V F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

/-- Use the signed inequality after removing the local collision allowance (sec:directions). -/
lemma adjusted (p : Draw A) (b l w s e : A → ℝ)
    (bp : ∀ i, 0 ≤ b i) (lp : ∀ i, 0 ≤ l i) (ep : ∀ i, 0 ≤ e i)
    (lp' : ∀ i, l i ≤ 1-b i) (sp : ∀ i, s i ≤ 1)
    (k : ∀ i, w i ≤ b i*s i+e i) (g : ∀ i, w i ≤ s i+l i)
    (he : p.E e ≤ 38/1000) (hs : p.E s ≤ Grove.Decode.limit) : signedMean p b l w < 14/100 := by
  have h := average_signed p b l (fun i => w i-3/4*e i) s (fun i => 1/4*e i) bp lp
    (fun i => mul_nonneg (by norm_num) (ep i)) lp' sp (fun i => by linarith only [k i])
    (fun i => by linarith only [g i,ep i]) (by rw [p.scale]; linarith only [he]) hs
  have c : p.E b ≤ 1 :=
    (p.mono (fun i => show b i ≤ 1 by linarith only [lp i,lp' i])).trans (p.const 1).le
  unfold signedMean main gamma at h ⊢
  rw [p.sub,p.scale] at h
  linarith only [h,he,mul_le_mul_of_nonneg_right c (p.nn ep)]
variable (ρ : Reports F)

/-- The chance of missing the most likely report is paid for by loss and collisions. -/
lemma off (q : Fintype.card F = 2^18) (w : rawLoss ρ ≤ fee) :
    (Lns).E (fun i => 1-top (ρ i)) ≤ 4/10 := by
  have t (i : Lines F) : 1-top (ρ i) ≤
      1-(Par).E (fun j => mass (P ρ i j)) + D ρ i := by
    have e : mass (ρ i).w ≤ top (ρ i) := by
      rw [← atom_mass]
      exact ((ρ i).mono (peak (ρ i).w)).trans ((ρ i).const _).le
    rw [D_eq]
    linarith only [e]
  have b := (Lns).mono t
  rw [Draw.add,Draw.sub,Draw.const,Draw.sub,Draw.const] at b
  change _ ≤ 1-Grove.Decode.secondMoment (P ρ) + _ at b
  rw [← raw_moment] at b
  have z := d_bound ρ q
  norm_num [Grove.Raw.err,fee,θ] at w z
  rw [Draw.sub,Draw.const]
  linarith only [b,z,w]

/-- The resulting average correction to the centered comparison is at most .038. -/
lemma small_price (q : Fintype.card F = 2^18) (w : rawLoss ρ ≤ fee) :
    (Lns).E (fun i => Grove.Raw.err+
      2*(Grove.Raw.err+√Grove.Raw.err)*(1-top (ρ i))) ≤ 38/1000 := by
  have k : √Grove.Raw.err ≤ 425/10000 := by rw [sqrt_le_iff]; norm_num [Grove.Raw.err]
  rw [Draw.add,Draw.const,Draw.scale]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (off ρ q w)
    (by unfold Grove.Raw.err; positivity))).trans ?_
  unfold Grove.Raw.err at *
  linarith only [k]
variable (q : Fintype.card F = 2^18) (h : tariff ρ ≤ fee)
include q h

/-- At low affinity the mean raw signed statistic is less than 0.14 (sec:directions). -/
theorem signed_small (k : (Lns).E (ss ρ) ≤ Grove.Decode.limit) :
    signedMean (Lns) (bs ρ) (ls ρ) (ws ρ) < 14/100 := by
  have w : rawLoss ρ ≤ fee := (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 433/100) (change_nn ρ))).trans h
  refine adjusted _ _ _ _ _ _ (fun i => (r_shape ρ i).bp)
    (fun i => (r_shape ρ i).lp) (fun i => add_nonneg
      (by norm_num [Grove.Raw.err] : 0 ≤ Grove.Raw.err)
      (mul_nonneg (by unfold Grove.Raw.err; positivity) (room _)))
    (fun i => (r_shape ρ i).lu) ?_ ?_ ?_
    (small_price ρ q w) k
  · intro i
    unfold ss affinity
    linarith only [best_cap (Par) readAt (mode ρ ∘ run i)]
  · exact fun i => sharp (Par) readAt (mode ρ ∘ run i) (ρ i)
      (by norm_num [Grove.Raw.err]) (small_collision q)
  · exact fun i => alt1 (Par) readAt (mode ρ ∘ run i) (ρ i)

end MIPStar.GapFormal.ScalePrice.Wide.Fine
end

/-! Raw rank comparison at the paired decoder rate. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide.Fine
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]
variable (ρ : Reports F)

/-- Derive the signed rank inequality from the raw tariff threshold (sec:directions). -/
theorem rank_ineq (h : tariff ρ ≤ fee) :
    1-2*fee ≤ signedMean (Lns) (bs ρ) (ls ρ) (ws ρ)+2*gamma*cov (U ρ) (P ρ) := by
  rw [tariff_moment] at h
  have i : (Pts).E (fun x => mass (U ρ x)) ≤
      Grove.Decode.inner (meanV (Pts) (U ρ)) (Z ρ)+cov (U ρ) (P ρ) := by
    rw [cov,show Z ρ = overall (P ρ) from rfl,add_sub_cancel]
    exact joint_ge ρ
  have k := rank_main h i (rank_cap ρ) (shape_mass _ (z_shape ρ)) (rank_jensen ρ)
  have b : spread (Z ρ) = (Lns).E (bs ρ) := spread_mean (Lns) (R ρ)
  have l : rest (Z ρ) = (Lns).E (ls ρ) := rest_mean (Lns) (R ρ)
  rw [b,l] at k
  exact k

/-- The pointwise modes are within .172 mean disagreement of their nearest reports
(sec:directions). -/
theorem modes (q : Fintype.card F = 2^18) (h : tariff ρ ≤ fee) :
    (Lns).E (errLine (mode ρ)) < 172/1000 := by
  by_contra! he
  refine incompatible (rank_ineq ρ h) (cov_paid ρ q h) (signed_small ρ q h ?_)
  unfold errLine at he
  rw [Draw.sub,Draw.const] at he
  unfold ss affinity Grove.Decode.limit
  rw [Draw.sub,Draw.scale,Draw.const]
  linarith only [he]
end MIPStar.GapFormal.ScalePrice.Wide.Fine
end

noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Wide.Fine
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]
variable (ρ : Reports F) (g : Label F)
variable (q : Fintype.card F = 2^18)
include q

/-- The nearby raw label has mean line failure below one half (sec:directions). -/
lemma tau_lt (h : tariff ρ ≤ fee) (k : apart (Pts) (mode ρ) g.val ≤ 1/2) :
    tau ρ g < 1/2 := by
  by_contra! e
  have p : 0 ≤ 2*tau ρ g-1 := by linarith only [e]
  have i := compared ρ g q
  have j := (loss_le ρ).trans h
  unfold fee θ at j
  unfold radius Grove.Raw.err at i
  linarith only [i,j,mul_le_mul_of_nonneg_left k p]
end MIPStar.GapFormal.ScalePrice.Wide.Fine
end

noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Wide.Fine
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

/-- Pay the raw threshold using quadratic loss and gain at the complementary agreement
(eq:momentgoal). -/
lemma rate {t : ℝ} (p : 0 ≤ t) (b : t ≤ 1/2) :
    fee ≤ 2*t*(edge-t) + θ*κ₀*Grove.Score.gain (1-t) := by
  have k := Grove.Score.rate p b
  unfold Grove.Score.edge Grove.h at k
  unfold edge Grove.Raw.err fee
  unfold θ at k ⊢
  linarith only [b,k]

/-- Every raw report law with low tariff recovers a function legal on all affine lines. The loss
term may be charged to the measured collision and spread (eq:momentgoal). -/
theorem recover (q : Fintype.card F = 2^18) (ρ : Reports F) (h : tariff ρ ≤ fee) :
    ∃ (g : Label F) (v : ℝ), 1/2 ≤ v ∧ v ≤ 1 ∧ v ≤ hit ρ g.val ∧
      fee ≤ loss ρ + θ*κ₀*Grove.Score.gain v := by
  obtain ⟨g,k⟩ := correct q (mode ρ) ((err_avg _).trans_lt (modes ρ q h))
  have a := tau_nn ρ g
  have b := tau_lt ρ g q h k
  refine ⟨g,1-tau ρ g,by linarith only [b],by linarith only [a],hit_tau ρ g,?_⟩
  exact (rate a b.le).trans (add_le_add (quadratic ρ g q) le_rfl)

end MIPStar.GapFormal.ScalePrice.Wide.Fine
end

/-! costdirections.tex and costfirst.tex. The raw score for any player. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Wide
open Grove Grove.Bill Grove.Raw HS Wire Real Channel Leakage
variable {F E Z ι κ : Type} [Field F] [Fintype F] [Field E] [Fintype E]
  [Fintype Z] [AddCommGroup Z] [Module F Z]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
namespace Chart
variable (c : Chart F E Z)
variable [DecidableEq E] (Q : Lines F → Projectors (Answer F) ι)
local notation "S₁" => (scan c.geometry (c.instruments Q))
variable (m : Player (scan c.geometry (c.instruments Q)) c.labels)

omit [Module F Z] in
/-- Prove the score inequality for a padded decoder using the raw recovery theorem
(sec:directions). -/
theorem paid (q : Fintype.card F = 2^18) : Grove.Raw.Price.ScoreBound m := by
  intro X p g
  change Fine.fee ≤ Score.debit S₁ X + _
  have v := mul_pos θ_pos Score.k_pos
  rcases le_total Fine.fee (Score.debit S₁ X) with e|e
  · exact e.trans (le_add_of_nonneg_right
      (mul_nonneg v.le (positive_pair (resol_pos S₁ m.good_pos) p)))
  have k := c.charged Q p g
  obtain ⟨a,t,u,i,h,j⟩ := Fine.recover q _ (k.trans e)
  rw [c.hit_eq Q p g] at h
  exact j.trans (add_le_add ((loss_le _).trans k)
    (mul_le_mul_of_nonneg_left (Score.lower m p g a u i h) v.le))

end Chart
end MIPStar.GapFormal.ScalePrice.Wide
end

/-! Raw decoder price for the paired first game. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Raw.Price
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Harmonic Block Real BridgeLift
variable {I J K Z E M V C T Z₀ B : ℝ}

/-- Aggregate the raw harmonic charges using the movement estimate (eq:blockprice). -/
lemma budget_bound (m : 0 ≤ M) (i : 0 ≤ I) (j : 0 ≤ J) (v : 0 ≤ V) (e : 0 ≤ E)
    (u : I ≤ 4*M) (w : J ≤ 4*M) (p : I+J ≤ 2417/1000*(2*M) + (1/3)*(2*Z))
    (s : √K ≤ √J+√V) (l : √V ≤ √(2*(err*E)) + √(rep*(V+I))) (d : C ≤ I+V+K) :
    C ≤ 2*(2.84*M + 0.014*E + Z/3) := by
  have a := (sqrt_le_iff.mp s).2
  have b := sq_nonneg (0.21*√J - √V)
  have g := move_bound m i v e u l
  linarith only [d,p,a,b,g,sq_sqrt j,sq_sqrt v,w,m,e]

/-- Pay for the two tests at the raw weights (eq:blockprice). -/
lemma settle_budget (m : 0 ≤ M) (e : 0 ≤ E) (z : 0 ≤ Z)
    (c : C ≤ 2*(2.84*M + 0.014*E + Z/3))
    (u : 2*T ≤ C) (w : 2*B ≤ C + Z₀) :
    lam*(1.24*B+(big-1.24)*T) + big*(1-Bill.keep)*E ≤
      1.24*(c₀*M + lam/2*Z₀) + (big-θ)*lam/2*(E+Z) := by
  unfold lam big Bill.keep θ c₀
  linarith only [u,w,c,m,e,z]
variable [Field F] (S : Scan F ι)

/-- Obtain the raw block funding condition from harmonic movement (eq:blockprice). -/
theorem funded (r : Travel S) : Funded S := by
  intro B p
  obtain ⟨V,k⟩ := exists_book p S
  obtain ⟨i,j⟩ := separate V p S k
  obtain ⟨u,w⟩ := mean_prices V p S k
  have m := Ramp.var_pos S p
  have en := Ramp.en_pos S p
  have t := budget_bound m (Ramp.Grid.nonneg _ (intra_nn V p S))
    (Ramp.Grid.nonneg _ (self_nn' V p S))
    (Ramp.Grid.nonneg _ (variety_nn V p S)) en i j (Harmonic.joint V p S k) (move_cap V p S)
    (r B p V k) (cost_bound V p S)
  simpa only [pow_two] using settle_budget m en (drift_nn S B p) t u w
end Raw.Price
end Grove
end MIPStar.GapFormal.ScalePrice
end

noncomputable section

namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw.Price
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "K₁" => ((1.24 : ℝ) • chargeOp m)
local notation "P₂" => (Ramp.priceOp S K₁)

/-- The scaled charge for a raw report is positive (costwhole.tex). -/
lemma charge_nn : 0 ≤ K₁ := smul_nonneg (by norm_num) (charge_pos m)

/-- Combine the scaled collision and block bounds into the raw insertion condition
(costwhole.tex). -/
theorem sufficient (s : ScoreBound m) (w : Funded S) : billSufficient S P₂ := by
  intro T B V a k g
  obtain ⟨u,v⟩ := k.tests g
  have f := mul_le_mul_of_nonneg_left v (by norm_num [big] : 0 ≤ big-1.24)
  have h := mul_le_mul_of_nonneg_left (score_price m s B k.pos (k.normalized g)) g.le
  have r := mul_le_mul_of_nonneg_left (loss_after S a B k.pos)
    (by norm_num [big] : 0 ≤ big)
  have b := block_price m w B k.pos V k.valid
  have c := k.price a g (charge_nn m)
  have e : payoff S T B V = tr ((1-T)*(B*B))-lam*effort S B V := by
    rw [payoff,k.star]
  have l := congrArg (fun t : ℝ => (big-θ)*t) e
  unfold Flow.slack
  linarith only [u,f,h,r,b,c,l]

/-- Conclude the static comparison for raw reports from the two tests (costwhole.tex). -/
theorem static_from_tests (s : ScoreBound m) (w : Funded S) : Static S K₁ := by
  apply fixed S _ (sufficient m s w)
  rw [scale_price m]
  exact (covers m).trans (by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right
      (by norm_num : (1:ℝ) ≤ 1.24) (Ramp.price_pos S (charge_pos m)))

end Raw.Price
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! Raw decoder price for the paired first game. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Raw.Price
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Ramp BridgeLift Block
variable [Field F] (S : Scan F ι) {X : Op ι} (h : 0 ≤ X)
local notation "C₁" => (Channel.variance (primary S))

/-- Pay the raw quadratic expense with the two linear coefficients (sec:scaleprice). -/
lemma linear_price {x y : ℝ} (p : 0 ≤ x) (k : 0 ≤ y) :
    bill x y ≤ 26.6*x^2+0.82*y^2 := by
  have g : √(2/t) ≤ 367608/1000000 := by rw [sqrt_le_iff]; norm_num [t]
  have q := mul_le_mul_of_nonneg_left g
    (mul_nonneg span_pos.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ce_pos.le)
      (mul_nonneg p (margin_nn p k))))
  have s := sq_nonneg (3.8*x-y)
  unfold bill
  norm_num [span,Bill.combined,ce,cv,mult,z,lam,θ,β,t,margin] at q ⊢
  linarith only [q,s,sq_nonneg x,sq_nonneg y]
end Raw.Price
end Grove
end MIPStar.GapFormal.ScalePrice
end

noncomputable section

namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw.Price
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Ramp BridgeLift Block
variable [Field F] (S : Scan F ι) {X : Op ι} (h : 0 ≤ X)
local notation "C₁" => (Channel.variance (primary S))
open Penalty

/-- Integrate the reduced reward on a common exact rule (sec:scaleprice). -/
theorem averaged {K : Op ι} (s : Raw.Price.Static S K) :
    ∃ Q : Grid, Fits Q (Ramp.spectra S h) ∧
      0.929*Q.avg (fun u => Ramp.score (Ramp.total S h u)) ≤
      Q.avg (fun u => digest S (priceOp S ((0.939:ℝ) • K)) (Ramp.total S h u)) := by
  obtain ⟨Z,k⟩ := path_total S h
  let φ := fun u => Ramp.score (Ramp.total S h u) -
    1000/929*digest S (priceOp S ((0.939:ℝ) • K)) (Ramp.total S h u)
  have c : Continuous (fun u => volumeWeight u * φ u) := by
    simp_rw [φ,mul_sub,mul_left_comm (volumeWeight _) (1000/929)]
    exact (path_score k).sub (continuous_const.mul (path_digest S k _))
  have e := integrate k φ c fun u a => by
    unfold φ
    linarith only [s _ (k.pos u) (k.le u a.1.le)]
  obtain ⟨Q,m,j⟩ := exact_grid (Ramp.spectra S h) φ (fun i => eig_nonneg _ _) c
  have g := j.le.trans e
  unfold φ at g
  rw [Grid.sub,Grid.mul] at g
  exact ⟨Q,m,by linarith only [g]⟩

/-- Linear trace inequality at first-game rates, keeping the original charge operator
(sec:scaleprice). -/
def Paid (r v e k : ℝ) : Prop :=
  0.929*gain*(r-e) ≤ (0.939*1.24)*(coeff/θ)*k + 26.6*(2*v) + 0.82*e

/-- Derive the raw linear trace inequality including the scaled charge (sec:scaleprice). -/
theorem integrated {K : Op ι} (p : 0 ≤ K) (s : Raw.Price.Static S ((1.24:ℝ) • K))
    (j : JointPrice S) (a : 0 ≤ X) :
    Paid (tr (X^2)) (tr (C₁ * X^2)) (energy S X) (tr (K*Channel.tau S (X^2))) := by
  obtain ⟨Q,b,d⟩ := averaged S a s
  unfold digest at d
  rw [score_total S a b,Grid.add,Grid.mul,Grid.mul] at d
  have v : 0 ≤ cv*β^2*Q.avg (Ramp.spread S a) := by
    refine mul_nonneg (mul_nonneg cv_pos.le (sq_nonneg _)) (Grid.nonneg _ ?_)
    intro u
    rw [split_spread]
    exact add_nonneg (Block.within_nn S a u) (Block.between_nn S a u)
  have c := Ramp.charge S a b (smul_nonneg (by norm_num : (0:ℝ) ≤ 0.939*1.24) p)
  rw [Matrix.smul_mul,tr_smul] at c
  rw [smul_smul] at d
  have r := linear_price (sqrt_nonneg (2*tr (C₁*X^2))) (sqrt_nonneg (energy S X))
  rw [sq_sqrt (mul_nonneg (by norm_num) (Ramp.var_pos S a)),sq_sqrt (Ramp.en_pos S a)] at r
  unfold Paid
  linarith only [d,j a Q b,c,v,r]

end Raw.Price
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costfirst.tex. Close the first-game feedback loop with J=P and K=16.4. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Raw.Price
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Hash
variable {p v l x r e k : ℝ}

/-- Retain the residual variance in the first comparison. -/
lemma moving_cap (hw : 0 ≤ 2*p-2*v) (hx : 0 ≤ x) (hl : 0 ≤ l)
    (a : (1-slope)*√l ≤ √(2*p-2*v)+slope*√x) :
    l ≤ 2.2*(p-v) + 0.0002*x := by
  have q := pow_le_pow_left₀ (mul_nonneg (by norm_num [slope]) (sqrt_nonneg _)) a 2
  have b := sq_nonneg (0.09*√(2*p-2*v) - slope*√x)
  rw [mul_pow,sq_sqrt hl,add_sq,mul_pow,sq_sqrt hx,sq_sqrt hw] at q
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hw] at b
  norm_num [slope] at q b
  linarith only [q,b,hw,hx]

/-- The exclusive branches give a second bound at lower slope. -/
lemma exclusive_cap (hp : 0 ≤ p) (hx : 0 ≤ x) (hl : 0 ≤ l)
    (a : (1-0.0022)*√l ≤ 1.055*√p+0.0022*√x) :
    l ≤ 1.172*p+0.000107*x := by
  have q := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sqrt_nonneg _)) a 2
  have b := sq_nonneg ((0.048*1.055)*√p - 0.0022*√x)
  rw [mul_pow,sq_sqrt hl,add_sq,mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hp] at q
  rw [sub_sq,mul_pow,mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hp] at b
  linarith only [q,b,hp,hx]

lemma tangent {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) :
    (√u+√z)^2 ≤ 3.68*u + (1+100/268)*z := by
  have a := sq_nonneg (2.68*√u-√z)
  rw [sub_sq,mul_pow,sq_sqrt hu,sq_sqrt hz] at a
  rw [add_sq,sq_sqrt hu,sq_sqrt hz]
  linarith only [a]

set_option maxHeartbeats 3400000 in
/-- Both active bounds together leave the required factor for physical failure. -/
theorem bound (hp : 0 ≤ p) (hv : 0 ≤ v) (hl : 0 ≤ l) (hx : 0 ≤ x)
    (hw : 0 ≤ 2*p-2*v) (cost : Paid r v e k) (fail : x ≤ r+106/100*l)
    (h : k ≤ Bill.total p p v l)
    (g : e ≤ v+(√(2*p-2*v)+√(6*l))^2)
    (f : (1-slope)*√l ≤ √(2*p-2*v)+slope*√x)
    (z : (1-0.0022)*√l ≤ 1.055*√p+0.0022*√x) : x ≤ 2*16.4^2*p := by
  have a := tangent hw (show 0 ≤ 6*l by positivity)
  have b := tangent (show 0 ≤ p-v by linarith) (show 0 ≤ 3*l by positivity)
  unfold Paid at cost
  norm_num [gain,coeff,β,t,θ] at cost
  norm_num [Bill.total,Bill.cost,a₁,b₁,q₁,c₀,G₀,w,α,ν,z₀,H₀,F₀,f₀,κ₀,θ,
    qP,qJ,credit,Fee.c,Fee.r,Fee.s,Fee.g,Fee.m,Fee.scale,Fee.d,β,lam,numerator,
    Scan.denominator,Prism.factor,Hash.chi] at h
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at b
  have q : x ≤ 382*p+116*v+75*l := by
    linarith only [hp,hv,hl,hw,cost,fail,h,g,a,b]
  linarith only [hp,q,moving_cap hw hx hl f,exclusive_cap hp hx hl z]

end Raw.Price
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! Raw cutoff estimate using the two exclusive point branches. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real
namespace Gate
variable (d : Gate A B ι) (u : A → ι → ℂ)

/-- An unmatched answer component vanishes on a supported array (eq:cutoff). -/
lemma off (e : ∀ a, d.test a *ᵥ u a = u a) (b : B) (a : A) (k : d.hit a b = false) :
    d.Q.E b *ᵥ u a = 0 := by
  have g := congrArg Matrix.conjTranspose (select_apply d.Q (d.hit a) b)
  rw [if_neg (by simp [k]),conjTranspose_zero,conjTranspose_mul,
    (d.Q.pos b).posSemidef.isHermitian.eq,select_star] at g
  rw [← e a,mulVec_mulVec,test,g,zero_mulVec]

/-- The mismatch of a supported mean costs at most the cutoff times its energy (eq:cutoff). -/
theorem supported (e : ∀ a, d.test a *ᵥ u a = u a) :
    d.bad (d.p.mean u) ≤ err*d.p.E (fun a => N₂ (u a)) := by
  have y : d.p.E (fun a => N₂ (u a)) =
      ∑ b, d.p.E (fun a => N₂ (d.Q.E b *ᵥ u a)) := by
    rw [← Draw.sum]
    simp only [Leakage.resolve]
  rw [bad_eq,y,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  have r : d.Q.E b *ᵥ d.p.mean u = d.p.mean (fun a => d.Q.E b *ᵥ u a) := by
    simp only [Draw.mean,Matrix.mulVec_smul,mulVec_sum]
  rw [r]
  have k := sparse_mean d.p (fun a => d.hit a b) _ (d.off u e b)
  have z : (1-d.prob b)*d.prob b ≤ err := by
    rcases (show d.prob b ≤ err ∨ d.prob b = 1 from d.few b) with p|p
    · nlinarith [sq_nonneg (d.prob b)]
    · rw [p]; simpa using err_pos.le
  refine (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (d.prob_le b))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right z (d.p.nn fun _ => sq_nonnegative _)
end Gate

namespace Gate
variable (d : Gate A B ι) (u : ι → ℂ)

/-- Bound mismatch after averaging a decomposition into matched and error terms (sec:label). -/
lemma cutoff (U V : A → ι → ℂ) (e : ∀ a, d.test a *ᵥ V a = V a) :
    √(d.bad (d.p.mean (fun a => U a + V a + d.sampled u a))) ≤
      √(d.p.E fun a => N₂ (U a)) + √err*√(d.p.E fun a => N₂ (V a)) +
      err*√(d.bad u) := by
  have m (x y : A → ι → ℂ) :
      d.p.mean (fun a => x a+y a) = d.p.mean x+d.p.mean y := by
    simp only [Draw.mean,smul_add,sum_add_distrib]
  rw [m,m,expected]
  refine (d.bad_add _ _).trans (add_le_add ((d.bad_add _ _).trans
    (add_le_add (sqrt_le_sqrt ((d.bad_le _).trans (d.p.jensen U))) ?_)) ?_)
  · rw [← sqrt_mul err_pos.le]; exact sqrt_le_sqrt (d.supported V e)
  · simpa only [sqrt_mul (sq_nonneg _),sqrt_sq err_pos.le] using sqrt_le_sqrt (d.missed_mean u)

end Gate
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end
