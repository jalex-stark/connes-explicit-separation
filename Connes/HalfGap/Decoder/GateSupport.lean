import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costdecode.tex eq:cutoff. The array supported
on the readout hit incurs only √h after projection and averaging. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Gate
variable [DecidableEq ι] (d : Gate A B ι) (u : A → ι → ℂ)

/-- An unmatched answer component vanishes on a supported array (eq:cutoff). -/
lemma off (e : ∀ a, d.test a *ᵥ u a = u a) (b : B) (a : A) (k : d.hit a b = false) :
    d.Q.E b *ᵥ u a = 0 := by
  have g := congrArg Matrix.conjTranspose (select_apply d.Q (d.hit a) b)
  rw [if_neg (by simp [k]),conjTranspose_zero,conjTranspose_mul,
    (d.Q.pos b).posSemidef.isHermitian.eq,select_star] at g
  rw [← e a,mulVec_mulVec,test,g,zero_mulVec]

/-- The mismatch of a supported mean costs at most the cutoff times its energy (eq:cutoff). -/
theorem supported (e : ∀ a, d.test a *ᵥ u a = u a) :
    d.bad (d.p.mean u) ≤ h*d.p.E (fun a => N₂ (u a)) := by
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
  have z : (1-d.prob b)*d.prob b ≤ h := by
    rcases (show d.prob b ≤ h ∨ d.prob b = 1 from d.few b) with p|p
    · nlinarith [sq_nonneg (d.prob b)]
    · rw [p]; simpa using h_pos.le
  refine (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (d.prob_le b))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right z (d.p.nn fun _ => sq_nonnegative _)

end Gate
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex and costgrove.tex. Triangle
inequality in the line mismatch seminorm and the active inner product. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Gate
variable [DecidableEq ι] (d : Gate A B ι) (u v : ι → ℂ)

/-- The square root of mismatch satisfies the triangle inequality (sec:label). -/
lemma bad_add :
    √(d.bad (u+v)) ≤ √(d.bad u) + √(d.bad v) := by
  have g (w : ι → ℂ) : d.bad w = N₂ (root d.J_pos *ᵥ w) := by
    rw [sq_gram,Bridge.gram,root_star,root_sq]; rfl
  rw [g,g,g,mulVec_add]
  exact sqrt_le_iff.mpr ⟨by positivity,Stack.vector_add _ _⟩

/-- Moving the input changes root mismatch by at most its distance (sec:label). -/
lemma bad_move :
    √(d.bad u) ≤ √(d.bad v) + √(N₂ (u-v)) := by
  have k := d.bad_add v (u-v)
  rw [add_sub_cancel] at k
  exact k.trans (add_le_add le_rfl (sqrt_le_sqrt (d.bad_le _)))

/-- Separate the active mismatch into an inner product and a cutoff error (sec:label). -/
lemma active :
    d.bad v ≤ ip (d.J *ᵥ v) (v-d.M *ᵥ u) + h*√(d.bad v)*√(d.bad u) := by
  have b := le_sqrt_of_sq_le (cauchy (root d.J_pos *ᵥ v)
    (root d.J_pos *ᵥ (d.M *ᵥ u)))
  rw [sqrt_mul (sq_nonnegative _),ip_adj,root_star,mulVec_mulVec,root_sq,
    sq_gram,sq_gram,Bridge.gram,root_star,root_sq] at b
  have k := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (d.missed_mean u))
    (sqrt_nonneg (d.bad v))
  rw [sqrt_mul (sq_nonneg _),sqrt_sq h_pos.le] at k
  rw [ip_adj,d.J_pos.posSemidef.isHermitian.eq,mulVec_sub,ip_sub_r]
  unfold bad at *
  linarith only [b,k]

/-- Bound mismatch after averaging a decomposition into matched and error terms (sec:label). -/
lemma cutoff (U V : A → ι → ℂ) (e : ∀ a, d.test a *ᵥ V a = V a) :
    √(d.bad (d.p.mean (fun a => U a + V a + d.sampled u a))) ≤
      √(d.p.E fun a => N₂ (U a)) + √h*√(d.p.E fun a => N₂ (V a)) +
      h*√(d.bad u) := by
  have m (x y : A → ι → ℂ) :
      d.p.mean (fun a => x a+y a) = d.p.mean x+d.p.mean y := by
    simp only [Draw.mean,smul_add,sum_add_distrib]
  rw [m,m,expected]
  refine (d.bad_add _ _).trans (add_le_add ((d.bad_add _ _).trans
    (add_le_add (sqrt_le_sqrt ((d.bad_le _).trans (d.p.jensen U))) ?_)) ?_)
  · rw [← sqrt_mul h_pos.le]; exact sqrt_le_sqrt (d.supported V e)
  · simpa only [sqrt_mul (sq_nonneg _),sqrt_sq h_pos.le] using sqrt_le_sqrt (d.missed_mean u)

end Gate
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex. The mass and two variances of
an array of matches for a fixed label under uniform line sampling. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- A parameter test for every line with the uniform parameter law (sec:label). -/
structure Cloud (F B ι : Type) [Fintype F] [Field F] [Fintype B] [Fintype ι] [DecidableEq ι] where
  gate : Line F → Gate F B ι
  uniform : ∀ w, (gate w).p = (Draw.uniform F)

namespace Cloud
variable [DecidableEq ι] (d : Cloud F B ι) (u v : ι → ℂ)

/-- Array of tested vectors indexed by line and parameter (sec:label). -/
def response (w : Line F) := (d.gate w).sampled u

/-- Mean mismatch cost over uniform lines (sec:label). -/
def cost := (Lns).E fun w => (d.gate w).bad u

/-- Mean tested vector on a specified line (sec:label). -/
def meanHit (w : Line F) := (d.gate w).M *ᵥ u

/-- Grand mean of the tested vectors (sec:label). -/
def overall := (Lns).mean (d.meanHit u)

/-- Variance of the tested line means (sec:label). -/
def variation := var (Lns) (d.meanHit u)

/-- The mean mismatch cost is nonnegative (sec:label). -/
lemma nonneg : 0 ≤ d.cost u := (Lns).nn fun w => (d.gate w).bad_nn u

/-- Changing the input controls the change in root mean mismatch (sec:label). -/
lemma triangle : √(d.cost u) ≤ √(d.cost v)+√(N₂ (u-v)) := by
  have h := (Lns).lift_add (fun w => (d.gate w).bad_move u v)
    (fun w => (d.gate w).bad_nn v) (fun _ => sq_nonnegative _)
  rwa [Draw.const] at h

/-- A parameter average gives the line mean (sec:label). -/
lemma avg (w : Line F) : (Par).mean (d.response u w) = d.meanHit u w :=
  (d.uniform w) ▸ (d.gate w).expected u

/-- The cutoff controls mean within-line variance (sec:label). -/
lemma inside : within (d.response u) ≤ h*d.cost u := by
  rw [cost,← Draw.scale,within]
  refine Draw.mono _ fun w => ?_
  rw [← d.uniform w]
  exact (d.gate w).sampled_var _

/-- Between-line variance is the variation of the mean hits (sec:label). -/
lemma outside : between (d.response u) = d.variation u := by
  simp only [between,avg,variation]

/-- Control the point function through its distance to the tested array (sec:label). -/
lemma point_cost (f : Point F → ι → ℂ) [CharP F 2] (q : Fintype.card F = 2^18) :
    √(var (Lns) (meanLine c f)) ≤ ratio*√(dist c f (d.response u)) +
      ratio*√h*√(d.cost u) := by
  refine (point_motion c f (d.response u) q).trans ?_
  rw [mul_add,mul_assoc ratio]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← sqrt_mul h_pos.le]; exact sqrt_le_sqrt (d.inside u)) ratio_nn)

/-- Use the point comparison to control variation of tested line means (sec:label). -/
lemma line_cost (f : Point F → ι → ℂ) [CharP F 2] (q : Fintype.card F = 2^18) :
    √(d.variation u) ≤ (1+ratio)*√(dist c f (d.response u)) +
      ratio*√h*√(d.cost u) := by
  rw [← d.outside,mul_assoc ratio]
  exact (line_motion c f _ q).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← sqrt_mul h_pos.le]; exact sqrt_le_sqrt (d.inside u)) ratio_nn))

end Cloud
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive. Different Young
weights on the constant part and on the centered part. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
local notation "Lns" => (Draw.uniform (Line F))
namespace Cloud
variable [DecidableEq ι] (d : Cloud F B ι) (u v : ι → ℂ)

/-- Difference from the mean tested vector on each line (eq:largeractive). -/
def residual (w : Line F) := v - d.meanHit u w

/-- Squared distance from the overall tested mean (eq:largeractive). -/
def drift := N₂ (v-d.overall u)

/-- Bound the residual inner product using drift and both line variances (eq:largeractive). -/
lemma weighted_inner :
    2*(Lns).E (fun w => ip (d.residual v v w) (d.residual u v w)) ≤
    d.cost v + d.drift u v + d.variation v + d.variation u/2 := by
  have g := split_inner (Lns) (d.residual v v) (d.residual u v)
  unfold residual at g
  simp only [var_sub,mean_diff,mean_const] at g
  refine g.trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  refine Draw.mono _ fun w => ?_
  have t := Leakage.effect v (d.gate w).J_pos (d.gate w).J_le
  rw [Gate.J,sub_mulVec,one_mulVec] at t
  rw [Gate.bad,Gate.J,sub_mulVec,one_mulVec]
  exact t

/-- Bound active cost by drift, line variances and the cutoff correction (eq:largeractive). -/
theorem active :
    d.cost v ≤ d.drift u v + d.variation v + d.variation u/2 +
      2*h*√(d.cost v)*√(d.cost u) := by
  have e := (Lns).mono fun w => (d.gate w).active u v
  have a := (Lns).cs (fun w => (d.gate w).bad_nn v) (fun w => (d.gate w).bad_nn u)
    (fun _ => le_rfl)
  have k := mul_le_mul_of_nonneg_left a h_pos.le
  have b := d.weighted_inner u v
  simp only [mul_assoc,Draw.add,Draw.scale,Gate.J,sub_mulVec,one_mulVec] at e
  unfold residual meanHit at b
  unfold cost at b ⊢
  linarith only [e,k,b]

end Cloud
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex eq:cutoff. Average one line bound
and use incidence only on the point function, for each fixed label. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
namespace Cloud
variable [DecidableEq ι] (d : Cloud F B ι) (u v : ι → ℂ)
variable (D : Point F → ι → ℂ) (U V : Line F → F → ι → ℂ)

/-- Mean squared size of a line and parameter array (eq:cutoff). -/
def size₂ := (Lns).E fun w => (Par).E fun t => N₂ (U w t)

/-- Mean mismatch on the line averages of a point function (eq:cutoff). -/
def projected := (Lns).E fun w => (d.gate w).bad (meanLine c D w)

omit [DecidableEq ι] in
/-- Mean squared size is nonnegative (eq:cutoff). -/
lemma size_nn : 0 ≤ size₂ U := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _

/-- Pass from the overall mean to line means at the cost of their variation (eq:cutoff). -/
lemma cost_project :
    √(d.cost ((Pts).mean D)) ≤ √(d.projected c D) + √(var (Lns) (meanLine c D)) := by
  have k := (Lns).lift_add
    (fun w => (d.gate w).bad_move ((Pts).mean D) (meanLine c D w))
    (fun w => (d.gate w).bad_nn _) (fun _ => sq_nonnegative _)
  have e : (Lns).E (fun w => N₂ ((Pts).mean D - meanLine c D w)) =
      var (Lns) (meanLine c D) := by
    simp only [Stack.flip_sub ((Pts).mean D)]
    change (Lns).spread (meanLine c D) _ = _
    rw [Draw.spread_eq,mean_line,ip_self,var,mean_line]
    ring
  rwa [e] at k
variable (e : ∀ w t, D (point c w t) = U w t + V w t + d.response u w t)
  (k : ∀ w t, (d.gate w).test t *ᵥ V w t = V w t)
include e k

/-- Average the line cutoff estimate over all lines (eq:cutoff). -/
lemma projection :
    √(d.projected c D) ≤ √(size₂ U)+√h*√(size₂ V)+h*√(d.cost u) := by
  have a := Draw.Pays.root (Lns)
    (fun w => (Par).nn (fun t => sq_nonnegative (U w t)))
  have b := Draw.Pays.root (Lns)
    (fun w => (Par).nn (fun t => sq_nonnegative (V w t)))
  have f := Draw.Pays.root (Lns) (fun w => (d.gate w).bad_nn u)
  refine ((a.add (b.scale (sqrt_nonneg h))).add (f.scale h_pos.le)).covers
    (fun w => (d.gate w).bad_nn _) (fun w => ?_)
  have l := (d.gate w).cutoff u (U w) (V w) (k w)
  rw [d.uniform] at l
  simp only [meanLine,e,response]
  exact l

/-- Combine the cutoff estimate with centered point incidence (eq:cutoff). -/
theorem cutoff [CharP F 2] (q : Fintype.card F = 2^18) :
    √(d.cost ((Pts).mean D)) ≤ √(size₂ U)+√h*√(size₂ V)+ratio*√(dist c D (d.response u)) +
      (h + ratio*√h)*√(d.cost u) := by
  exact (d.cost_project c D).trans ((add_le_add
    (d.projection c u D U V e k) (d.point_cost c u D q)).trans_eq (by ring))

end Cloud
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdirections.tex and costdecode.tex. Exactly the
degree-14 dichotomy for legal labels under the chosen chart. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
variable [DecidableEq F]

/-- Incidence data and the dichotomy between perfect and sparse label matches (sec:directions). -/
structure Design (e : Geometry F) (f : A → Point F → F) : Prop where
  lines : e.lines = through c
  rare : ∀ a w b,
    let x := fun t => point c w t
    let p := rate (Draw.uniform F) (fun t => decide (e.scalar (x t) b = f a (x t)))
    p ≤ h ∨ p = 1
open Codes
variable (b : Bundle F) (s : Fin 17 ↪ F)

/-- Read the point prediction from a successful legal label (sec:directions). -/
def report (a : Label F) := reading s (some a)

/-- The actual chart and line protocol satisfy the match dichotomy (sec:directions). -/
theorem design (q : Fintype.card F = 2^18) :
    Design (chart s) (b.geometry s) (report s) := by
  refine ⟨rfl,?_⟩
  intro a w y
  dsimp only
  have r (t : F) :
      report s a (point (chart s) w t) = evalAt (n:=13) t (answer (some a) w) := by
    rw [report,reading,point,LinearEquiv.apply_symm_apply,predicts]
  have g (t : F) :
      (b.geometry s).scalar (point (chart s) w t) y = evalAt (n:=13) t y := by
    simp only [Bundle.geometry,Codes.scalar,point,LinearEquiv.apply_symm_apply,param]
  simp only [rate,r,g,decide_eq_true_eq]
  by_cases e : y = answer (some a) w
  · right; simp only [e,if_true,Draw.const]
  left
  have z := Wire.collision 13 y (answer (some a) w) e
  rw [q] at z
  have z₁ := z.trans (show ((13:ℕ):ℝ)/((2^18:ℕ):ℝ) ≤ h by norm_num [h])
  exact z₁

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive. Coefficients for
combining the two stacks, with exact algebraic square roots. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Charge the two variation bounds together to the retained weight (eq:largeractive). -/
lemma stacked {x y a b n D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ D)
    (ex : √x ≤ (1+ratio)*√a+edge*D) (ey : √y ≤ (1+ratio)*√b+edge*D)
    (hu : 51/100*(b/2+a) ≤ n) :
    x+y/2 ≤ (√(2*n)+√(3/2)*edge*D)^2 := by
  have r := ratio_nn
  have e := edge_nn
  have a' := (sq_sqrt hx).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) ex 2)
  have b' := (sq_sqrt hy).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) ey 2)
  have p : (1+ratio)*√(a+b/2) ≤ √(2*n) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [hu,mul_le_mul_of_nonneg_right ratio_cap (show 0 ≤ a+b/2 by positivity)]
  have g := (mul_le_mul_of_nonneg_left (root_split ha hb)
    (show 0 ≤ 1+ratio by positivity))
  have i : 0 ≤ n := le_trans (by positivity) hu
  rw [add_sq,mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),sq_sqrt (by positivity)]
  have k : (1+ratio)*(√a+√b/2) ≤ √(3/2)*√(2*n) :=
    g.trans (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left p (sqrt_nonneg _))
  rw [add_sq,mul_pow,sq_sqrt ha] at a'
  rw [add_sq,mul_pow,sq_sqrt hb] at b'
  linarith only [a',b',mul_le_mul_of_nonneg_right k (mul_nonneg e hd), hu,
    mul_le_mul_of_nonneg_right ratio_cap (show 0 ≤ a+b/2 by positivity)]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex, realization of the conditional
line arrays by the measurement on the second player. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
open Decoder
variable (v : ι × κ → ℂ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
namespace Design
variable (a : A)

/-- Realize the conditional parameter tests using the opposite line measurement (sec:label). -/
def screen (ι : Type) [Fintype ι] [DecidableEq ι] (d : Design c e f)
    (N : Instruments F κ) (a : A) : Cloud F (Word F) (ι × κ) where
  gate w := {
    p := (Par)
    Q := (Actor.right ι).pvm (N.line w)
    hit t b := decide (e.scalar (point c w t) b = f a (point c w t))
    few := d.rare a w }
  uniform _ := rfl

omit [Fintype A] in
/-- The sampled test equals the lifted point readout on the given line (sec:label). -/
lemma single (w : Line F) (t : F) :
    ((d.screen ι N a).gate w).test t =
      (BR).op (((scan e N).P (point c w t) w).E (f a (point c w t))) := by
  simp only [screen,Gate.test,BridgeWalsh.select,Actor.pvm,scan,HS.coarse,
    BridgeHybrid.group,BridgeHybrid.part,map_sum,decide_eq_true_eq]
  exact sum_congr rfl fun b _ => by split <;> simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
/-- Exchange uniform line and parameter sampling for point and incident line sampling
(sec:label). -/
lemma across (c : Chart F) (G : Point F → Line F → Op ι) :
    mix (Lns).w (fun w => mix (Par).w fun t => G (point c w t) w) =
    mix (Pts).w (fun z => mix (through c z).w (G z)) := by
  ext i j
  apply Complex.ext
  · simp only [m_re]; exact (through_E c fun z w => (G z w i j).re).symm
  · simp only [m_im]; exact (through_E c fun z w => (G z w i j).im).symm

omit [Fintype A] in
/-- Averaging the line matches gives the opposite prediction effect (sec:label). -/
lemma screen_mean :
    mix (Lns).w (fun w => ((d.screen ι N a).gate w).M) =
    (BR).op (prediction (scan e N) f a) := by
  change mix (Lns).w (fun w => mix (Par).w (fun t => ((d.screen ι N a).gate w).test t)) = _
  simp only [single,Actor.mix_op]
  rw [across c (G:=fun x w => ((scan e N).P x w).E (f a x))]
  simp only [prediction,scan,d.lines]
  rfl

omit [Fintype A] in
/-- The overall response is the opposite prediction applied to the vector (sec:label). -/
lemma response_mean :
    (d.screen ι N a).overall v = (BR).op (prediction (scan e N) f a) *ᵥ v := by
  rw [← screen_mean d N a,apply_mix]
  rfl

omit [Fintype A] in
/-- The line mismatch cost is the pairing with opposite prediction failure (sec:label). -/
lemma screen_cost :
    (d.screen ι N a).cost v = pair v 1 (missLabel (scan e N) f a) := by
  have g := m_ip (Lns) (fun w => ((d.screen ι N a).gate w).J) v v
  rw [show (d.screen ι N a).cost v = _ from g.symm]
  simp only [Gate.J,m_sub,m_const,screen_mean,missLabel]
  change _ = ip v ((BR).op (1 - prediction (scan e N) f a) *ᵥ v)
  rw [map_sub,map_one]

end Design
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive. The U and E
stack factors before acting on the shared vector. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
namespace Player
variable (m : Player S f)

/-- Square root factor of a label effect (eq:largeractive). -/
def U (a : A) := root (m.t1_pos a)

/-- Factor of a successful effect after applying the dual (eq:largeractive). -/
def E (a : A) := m.U a * m.Z

/-- The unweighted factor has Gram matrix equal to the label effect (eq:largeractive). -/
lemma gram_U (a : A) : Bridge.gram (m.U a) = m.T₁ a := by
  rw [Bridge.gram,U,root_star,root_sq]

/-- The weighted factor has Gram matrix equal to label success (eq:largeractive). -/
lemma gram_E (a : A) : Bridge.gram (m.E a) = m.success a := by
  rw [Bridge.gram,E,conjTranspose_mul,Z_herm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ ((m.U a)ᴴ)]
  have h := m.gram_U a
  unfold Bridge.gram at h
  rw [h,success]

/-- Slackness identifies multiplication by the prediction with the weighted factor
(eq:largeractive). -/
lemma U_mean (a : A) : m.U a * prediction S f a = m.E a := (m.label_action a).symm

/-- Squared dual deficit is bounded by physical failure (eq:largeractive). -/
lemma H_failure : m.H^2 ≤ m.failure := by
  have e := sq_contr m.Z_pos m.Z_le
  have a := (show m.good ≤ m.Z^2 from (le_add_of_nonneg_right
    (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) m.t0_pos)).trans_eq m.square.symm).trans e
  rw [failure,H,pow_two,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  rw [pow_two] at e
  exact sub_le_sub (sub_le_sub le_rfl a) (sub_nonneg.mpr e) |>.trans_eq (sub_zero _)

/-- Physical failure controls the sum of squared factor changes (eq:largeractive). -/
lemma gram_move :
    ∑ a, Bridge.gram (m.U a-m.E a) ≤ m.failure := by
  have e (a) : Bridge.gram (m.U a-m.E a) = m.H * m.T₁ a * m.H := by
    have k : m.U a-m.E a = m.U a * m.H := by rw [H,Matrix.mul_sub,Matrix.mul_one]; rfl
    rw [k,Bridge.gram,conjTranspose_mul,m.H_pos.posSemidef.isHermitian.eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ ((m.U a)ᴴ)]
    exact congrArg (fun X => m.H * X * m.H) (m.gram_U a)
  simp only [e,← Matrix.sum_mul,← Matrix.mul_sum,m.sumT]
  exact (sandwich_le m.P_le m.H_pos.posSemidef.isHermitian.eq).trans
    (by rw [Matrix.mul_one,← pow_two]; exact m.H_failure)

end Player
end Grove
end MIPStar.GapFormal.Dim17
end
