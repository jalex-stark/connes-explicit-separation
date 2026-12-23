import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.DecodeCoarse
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HarmonicDrift
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.StackFactors
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! costrank.tex, eq:rank and consequence at (4.33,.49). -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open scoped ScalePrice.Grove.Decode
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
variable (ρ : Reports F)

/-- Low charged loss forces a lower bound on the signed mean plus covariance (eq:rank). -/
theorem rank_ineq (h : tariff ρ ≤ θ) :
    1-2*θ ≤ signedMean (Lns) (bs ρ) (ls ρ) (ws ρ)+2*gamma*cov (U ρ) (P ρ) := by
  rw [tariff_moment] at h
  have i : (Pts).E (fun x => mass (U ρ x)) ≤
      inner (meanV (Pts) (U ρ)) (Z ρ)+cov (U ρ) (P ρ) := by
    rw [cov,Z,add_sub_cancel]
    exact joint_ge ρ
  have k := rank_main h i (rank_cap ρ) (shape_mass _ (z_shape ρ)) (rank_jensen ρ)
  have b : spread (Z ρ) = (Lns).E (bs ρ) := spread_mean (Lns) (R ρ)
  have l : rest (Z ρ) = (Lns).E (ls ρ) := rest_mean (Lns) (R ρ)
  rw [b,l] at k
  exact k

/-- Minimum disagreement of a function on one line with a legal report (eq:rank). -/
def errLine (f : Point F → F) (w : Line F) :=
  1-best (Par) readAt (f ∘ run w)

/-- The pointwise modes are within .172 mean disagreement of their nearest reports (eq:rank). -/
theorem modes [CharP F 2] (q : Fintype.card F = 2^18) (h : tariff ρ ≤ θ) :
    (Lns).E (errLine (mode ρ)) < 172/1000 := by
  by_contra! he
  refine incompatible (rank_ineq ρ h) (cov_paid ρ q h) (signed_small ρ q h ?_)
  unfold errLine at he
  rw [Draw.sub,Draw.const] at he
  unfold ss affinity limit
  rw [Draw.sub,Draw.scale,Draw.const]
  linarith only [he]

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costdirections.tex. In a direction basis, every coordinate has slope degree ≤ 17. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Wire Curve Finset Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F I J : Type} [Field F] {n m : ℕ}
open SumTest
namespace Codes
open Module

/-- A linear functional on the direction path has degree at most seventeen in slope
(sec:directions). -/
lemma dual_path (l : Dual F (Point F)) (x : Point F) (t : F) :
    Degree 16 (fun s => l (x+t • direction s)) := by
  have k : Degree 16 (fun s => l (direction s)) :=
    ⟨poly (n:=16) (weights l),poly_degree _,fun s => (eval_dir l s).symm⟩
  simp only [map_add,map_smul,smul_eq_mul]
  exact (Degree.const 16 (l x)).add ((Degree.const 0 t).mul k)
variable [Fintype F] (a : Fin 17 ↪ F) (f : Point F → F)

/-- Bound the degree along the slope variable by 3536 (sec:directions). -/
theorem slope_degree (h : ∀ x i, Degree 13 (fun t => f (x+t • direction (a i))))
    (x : Point F) (t : F) :
    Degree 3536 (fun s => f (x+t • direction s)) := by
  have e : Degree.axes 13 (fun z => f (chart a z)) := by
    intro i z
    convert h (chart a (Function.update z i 0)) i using 1
    funext r
    exact congrArg f (patch a z i r)
  let E : Fin 14 ↪ F := (Fin.castLEEmb (by decide : 14 ≤ 17)).trans a
  let path := fun s => (chart a).symm (x+t • direction s)
  have k (i : Fin 17) : Degree 16 (fun s => path s i) :=
    dual_path ((LinearMap.proj i).comp (chart a).symm.toLinearMap) x t
  have d := Degree.substitute E e path k
  simpa only [path,LinearEquiv.apply_symm_apply,Fintype.card_fin] using d

end Codes
end MIPStar.GapFormal.Dim17
end

/-! costdirections.tex, restoring all directions by interpolation in the slope. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Wire Curve Finset Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F I J : Type} [Field F] {n m : ℕ}
open SumTest
namespace Codes
variable [Fintype F]

/-- Retaining more than 17·16·13 directions suffices without an agreement premise
(sec:directions). -/
theorem restore (S : Finset F) (k : 3536 < #S) (f : Point F → F)
    (h : ∀ s ∈ S, ∀ x, Degree 13 (fun t => f (x+t • direction s))) : Legal f := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 17) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let E : S ↪ F := ⟨Subtype.val,Subtype.val_injective⟩
  intro x s
  have p (t : F) := slope_degree (a.trans E) f (fun y i => h _ (a i).prop y) x t
  exact Degree.propagate E (fun d u => f (x+u • direction d)) p
    (by rw [Fintype.card_coe]; exact k) (fun i => h _ i.prop x) s

end Codes
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex. A wrong report can still agree on a small set of parameters. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
variable (ρ : Reports F)
variable (g : Codes.Label F)

/-- Probability of a line report different from the label's restriction (sec:directions). -/
def failure (w : Line F) := 1-(ρ w).w (Codes.answer (some g) w)

/-- Mean line failure probability (sec:directions). -/
def tau := (Lns).E (failure ρ g)

/-- Point probability of missing the given label (sec:directions). -/
def zeta (x : Point F) := 1-(pointLaw ρ x).w (g.val x)

omit [Fintype F] in
/-- Reading the label's line answer gives its value on the line (sec:directions). -/
lemma reads (w : Line F) (t : F) : readAt t (Codes.answer (some g) w) = g.val (run w t) :=
  Codes.predicts (some g) w t

/-- Line failure is nonnegative (sec:directions). -/
lemma fail_nn (w : Line F) : 0 ≤ failure ρ g w := sub_nonneg.mpr (weight_max _ _)

/-- Line failure is at most one (sec:directions). -/
lemma fail_cap (w : Line F) : failure ρ g w ≤ 1 := sub_le_self _ ((ρ w).pos _)

/-- Mean line failure is nonnegative (sec:directions). -/
lemma tau_nn : 0 ≤ tau ρ g := (Lns).nn (fail_nn ρ g)

/-- Mean line failure is at most one (sec:directions). -/
lemma tau_cap : tau ρ g ≤ 1 := ((Lns).mono (fail_cap ρ g)).trans ((Lns).const _).le

/-- Point failure is nonnegative (sec:directions). -/
lemma zeta_nn (x : Point F) : 0 ≤ zeta ρ g x := sub_nonneg.mpr (weight_max _ _)

/-- Point failure is at most the incident average of line failures (sec:directions). -/
lemma zeta_le (x : Point F) : zeta ρ g x ≤ across (failure ρ g) x := by
  unfold zeta across failure
  rw [Draw.sub,Draw.const]
  apply sub_le_sub_left
  change _ ≤ (Par).E (fun s => (nearby ρ x s).w (g.val x))
  refine (Par).mono fun s => ?_
  have e := atom_le (ρ (name x s)) (readAt (x 0)) (Codes.answer (some g) (name x s))
  rw [reads,line_point] at e
  exact e

/-- Point agreement is at least one minus mean line failure (sec:directions). -/
lemma hit_tau : 1-tau ρ g ≤ hit ρ g.val := by
  have k := (Pts).mono (zeta_le ρ g)
  rw [across_mean] at k
  unfold zeta at k
  rw [Draw.sub,Draw.const] at k
  unfold tau hit
  linarith only [k]

/-- The degree bound limits how often wrong reports can agree after evaluation (sec:directions). -/
lemma zeta_lower (q : Fintype.card F = 2^18) :
    (1-Grove.h)*tau ρ g ≤ (Pts).E (zeta ρ g) := by
  have k (w : Line F) : (1-Grove.h)*failure ρ g w ≤
      1 - (Par).E (fun t => (localLaw ρ w t).w (g.val (run w t))) := by
    have e := random_fibre (ρ w) (Par) readAt (small_collision q) (Codes.answer (some g) w)
    simp only [reads] at e
    unfold failure
    change _ ≤ 1 - (Par).E (fun t => ((ρ w).map (readAt t)).w (g.val (run w t)))
    linarith only [e]
  have i := incident (fun x w => (localLaw ρ w (x 0)).w (g.val x))
  simp only [param] at i
  have j := (Lns).mono k
  rw [Draw.scale,Draw.sub,Draw.const,← i] at j
  unfold zeta
  rw [Draw.sub,Draw.const]
  exact j

/-- Apply incidence to the variation of conditional line failure (sec:directions). -/
lemma fail_var [CharP F 2] (q : Fintype.card F = 2^18) :
    Moving.variance (Pts) (across (failure ρ g)) ≤ W.s₀*tau ρ g := by
  refine (across_var q (failure ρ g)).trans (mul_le_mul_of_nonneg_left ?_
    (by norm_num [W.s₀]))
  refine (sub_le_self _ (sq_nonneg _)).trans ((Lns).mono fun w => ?_)
  rw [pow_two]
  exact mul_le_of_le_one_right (fail_nn ρ g w) (fail_cap ρ g w)

/-- Bound mean absolute deviation of conditional failure by the incidence radius
(sec:directions). -/
lemma fail_deviation [CharP F 2] (q : Fintype.card F = 2^18) :
    (Pts).E (fun x => |across (failure ρ g) x - tau ρ g|) ≤ radius := by
  have k := sub_nonneg.mp (variance_pos (Pts) (fun x => |across (failure ρ g) x - tau ρ g|))
  simp only [sq_abs] at k
  apply le_of_sq_le_sq _ rad_ok.1.le
  refine k.trans ?_
  have i := dist_moment (Pts) (across (failure ρ g))
  rw [across_mean] at i
  rw [tau,i]
  have e := fail_var ρ g q
  unfold Moving.variance at e
  rw [across_mean] at e
  exact e.trans ((mul_le_of_le_one_right (by norm_num [W.s₀]) (tau_cap ρ g)).trans rad_ok.2)

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex. Compare the most probable symbol to a nearby label. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
variable (ρ : Reports F)
variable (g : Codes.Label F)

/-- Apply the symbol inequality to a label near the point modes (sec:directions). -/
lemma compared [CharP F 2] (q : Fintype.card F = 2^18) :
    1-loss ρ ≤ 1-tau ρ g + (2*tau ρ g-1)*apart (Pts) (mode ρ) g.val +
      radius + Grove.h := by
  have k := (Pts).mono fun x => compare_symbol (pointLaw ρ x) (g.val x)
    (tau ρ g) _ (zeta_le ρ g x)
  change (Pts).E (fun x => mass (pointLaw ρ x).w) ≤
    (Pts).E (fun x => 1-tau ρ g + (2*tau ρ g-1)*miss (mode ρ x) (g.val x) +
      |across (failure ρ g) x-tau ρ g|+(across (failure ρ g) x-zeta ρ g x)) at k
  rw [Draw.add,Draw.add,Draw.add,Draw.const,Draw.scale,Draw.sub,across_mean] at k
  have i : (Lns).E (failure ρ g) = tau ρ g := rfl
  rw [i] at k
  unfold loss apart
  linarith only [k,fail_deviation ρ g q,zeta_lower ρ g q,
    mul_le_of_le_one_right Grove.h_pos.le (tau_cap ρ g)]

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex and eq:momentgoal in costdirections.tex. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
variable (ρ : Reports F)
variable (g : Codes.Label F)
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- A nearby legal label has mean report failure strictly below one half (eq:momentgoal). -/
lemma tau_lt (h : tariff ρ ≤ θ) (k : apart (Pts) (mode ρ) g.val ≤ 1/2) :
    tau ρ g < 1/2 := by
  by_contra! e
  have p : 0 ≤ 2*tau ρ g-1 := by linarith only [e]
  have i := compared ρ g q
  have j := (loss_le ρ).trans h
  unfold θ at j
  unfold radius Grove.h at i
  linarith only [i,j,mul_le_mul_of_nonneg_left k p]

/-- Control the mean square of point failure by the first two line moments (eq:momentgoal). -/
lemma zeta_square : (Pts).E (fun x => (zeta ρ g x)^2) ≤ (tau ρ g)^2 + W.s₀*tau ρ g := by
  have e := fail_var ρ g q
  unfold Moving.variance at e
  rw [across_mean] at e
  have k := (Pts).mono fun x => pow_le_pow_left₀ (zeta_nn ρ g x) (zeta_le ρ g x) 2
  exact k.trans (by rw [add_comm]; exact sub_le_iff_le_add.mp e)

/-- Relate the quadratic in mean line failure to point collision loss (eq:momentgoal). -/
lemma quadratic : 2*tau ρ g*(Score.edge-tau ρ g) ≤ loss ρ := by
  have i (x : Point F) : 2*zeta ρ g x - 2*(zeta ρ g x)^2 ≤
      1-mass (pointLaw ρ x).w := by
    unfold zeta
    linarith only [two_classes (pointLaw ρ x) (g.val x)]
  have k := (Pts).mono i
  rw [Draw.sub,Draw.scale,Draw.scale,Draw.sub,Draw.const] at k
  unfold Score.edge loss
  linarith only [zeta_lower ρ g q,zeta_square ρ g q,k]

/-- A label sufficiently close to the modes gives classical recovery (eq:momentgoal). -/
theorem recover_near (h : tariff ρ ≤ θ) (k : apart (Pts) (mode ρ) g.val ≤ 1/2) :
    Recovered ρ :=
  ⟨g,tau ρ g,tau_nn ρ g,tau_lt ρ g q h k,hit_tau ρ g,quadratic ρ g q⟩

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costdirections.tex. Integer parameters of the asymmetric locator for degree 14. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}
open MIPStar.GapFormal.Signal (Draw)
open Grove.Decode SumTest
variable [Fintype F]

/-- Check the asymmetric dimension margins at the chosen degree and field size (sec:directions). -/
lemma margins : Margin 262144 116654 249036 13 := by constructor <;> norm_num
variable (q : Fintype.card F = 2^18)
include q

omit [Field F] in
/-- The field size gives the required relative distance (sec:directions). -/
lemma relative : 2*ell ≤ sep F 13 := by norm_num [sep,ell,q]

/-- The low-discrepancy case leaves enough locator coefficients (sec:directions). -/
lemma enough {r c : F → F[X]}
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) :
    #(bad r c) < (116654+1)*(249036+1) := by
  rw [bad_rate,q] at h
  have t : (#(bad r c):ℝ) < (116654+1)*(249036+1) := by
    norm_num [cutoff] at h
    linarith only [h]
  exact_mod_cast t

/-- Bound the exceptional rate on the shorter side of the locator (sec:directions). -/
lemma short_side {r s : F → F[X]} (h : #(exceptional r s) ≤ 116654) : rate r s ≤ ell := by
  rw [rate_eq,q]
  have i : (#(exceptional r s):ℝ) ≤ 116654 := by exact_mod_cast h
  norm_num [ell]
  linarith only [i]

end MIPStar.GapFormal.Dim17.Plane
end

/-! costdirections.tex, eq:contract. Both exceptional lists together. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}
open MIPStar.GapFormal.Signal (Draw)
open Grove.Decode SumTest
variable [Fintype F]

/-- Bound the sum of the two rates from the rectangle inequality (eq:contract). -/
lemma rate_bound {x y : ℝ} (h : 2*ell*(x+y)-2*(x*y) ≤ 2*cutoff) (k : y ≤ ell) :
    x+y ≤ 2*(ell-cutoff) := by
  have p : x < ell := by
    by_contra! z
    linarith only [h,ellipse,sq_nonneg cutoff,mul_nonneg
      (sub_nonneg.mpr z) (sub_nonneg.mpr k)]
  by_contra! z
  have i : 0 ≤ ell-(x+y)/2 := by linarith only [k,p]
  have j : ell-(x+y)/2 ≤ cutoff := by linarith only [z]
  linarith only [h,ellipse,sq_nonneg (x-y),pow_le_pow_left₀ i j 2]
variable {r s c t : F → F[X]} (q : Fintype.card F = 2^18)
include q

/-- Control both lists of exceptional slices simultaneously (eq:contract). -/
lemma sum_small (hr : Bounds 13 r) (hc : Bounds 13 c)
    (hs : Bounds 13 s) (ht : Bounds 13 t) (e : ∀ x y, cells s x y = cells t y x)
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) (j : #(exceptional c t) ≤ 116654) :
    rate r s + rate c t ≤ 2*(ell-cutoff) := by
  refine rate_bound ?_ (short_side q j)
  have i := mul_le_mul_of_nonneg_right (relative q) (add_nonneg (rate_nn r s) (rate_nn c t))
  linarith only [i,separated _ _ hr hs,separated _ _ hc ht,rectangle (r:=r) (c:=c) e,h]

end MIPStar.GapFormal.Dim17.Plane
end

/-! costdirections.tex, eq:contract. Pay a squared deviation on exceptional rows. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}
open MIPStar.GapFormal.Signal (Draw)
open Grove.Decode SumTest
variable [Fintype F]
local notation "μ" => (Draw.uniform F)
variable {f : Grid F} {r c s t : F → F[X]}

/-- On each incorrect row the transverse approximation must pay a minimum cost (eq:contract). -/
lemma slice_error (q : Fintype.card F = 2^18) (hr : Bounds 13 r)
    (h : Nearest 13 f (cells r))
    (hs : Bounds 13 s) (e : cells s = rev (cells t)) {y : F} (z : r y ≠ s y) :
    ell-rate c t ≤ cost f (rev (cells c)) y := by
  have k : sep F 13 ≤ cost (cells r) (cells s) y := far (hr y) (hs y) z
  have a := cost_tri (cells r) f (cells s) y
  rw [cost_symm (cells r) f] at a
  have b := cost_tri f (rev (cells c)) (cells s) y
  have j := h.le _ (fits_cells hs) y
  rw [e] at k a b j
  linarith only [k,a,b,j,cross_cost c t y,relative q]

/-- Use squared deviations of row costs to pay for exceptional rows (eq:contract). -/
theorem charge (q : Fintype.card F = 2^18) (hr : Bounds 13 r) (h : Nearest 13 f (cells r))
    (hs : Bounds 13 s) (e : cells s = rev (cells t)) (u v : ℝ) (p : 0 ≤ v) :
    rate r s * (2*v*(ell-rate c t-u)-v^2) ≤ dev f (rev (cells c)) u := by
  rw [rate,← Draw.scale']
  apply (μ).mono
  intro y
  by_cases z : r y = s y
  · rw [show cuts r s y = 0 from if_pos z,zero_mul]; exact sq_nonneg _
  rw [show cuts r s y = 1 from if_neg z,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (slice_error (c:=c) q hr h hs e z) p,
    sq_nonneg (cost f (rev (cells c)) y-u-v)]

end MIPStar.GapFormal.Dim17.Plane
end

/-! costdirections.tex, eq:contract. One plane, including the large-discrepancy case. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}
open MIPStar.GapFormal.Signal (Draw)
open Grove.Decode SumTest
variable [Fintype F]
variable {f g k H J : Grid F} {t u v : ℝ}

/-- Bound the cost of correcting the opposite approximation by its exceptional rate
(eq:contract). -/
lemma cost_of_correct {c r s : F → F[X]} (h : Nearest 13 (rev (cells c)) H)
    (hs : Bounds 13 s) (e : cells s = rev (cells r)) :
    gap (rev (cells c)) H ≤ rate c r := by
  have i := h.mean (fits_cells hs)
  rw [e,gap_rev] at i
  exact i.trans (gap_rate c r)

/-- Control both second corrections on a plane by first-step squared deviations (eq:contract). -/
theorem contract (q : Fintype.card F = 2^18) (g₁ : Nearest 13 f g)
    (k₁ : Nearest 13 (rev f) k) (g₂ : Nearest 13 (rev k) H)
    (k₂ : Nearest 13 (rev g) J) (p : 0 ≤ t) (i : u ≤ cutoff-t) (j : v ≤ cutoff-t) :
    (gap (rev k) H+gap (rev g) J)*t^2 ≤ dev f (rev k) u+dev (rev f) (rev g) v := by
  rcases le_or_gt (2*cutoff) (gap g (rev k)) with z|z
  · refine le_trans (mul_le_mul_of_nonneg_right (show gap (rev k) H+gap (rev g) J ≤ 2 by
      linarith only [gap_cap (rev k) H,gap_cap (rev g) J]) (sq_nonneg _)) ?_
    apply large p i j (dev_mean f (rev k) u) (dev_mean (rev f) (rev g) v)
    rw [gap_rev,gap_symm f g,add_comm]
    exact z.trans (gap_tri g f _)
  obtain ⟨r,hr,rfl⟩ := represent g₁.fits
  obtain ⟨c,hc,rfl⟩ := represent k₁.fits
  obtain ⟨a,b,ha,hb,e,_,y⟩ := asymmetric hr hc
    (by rw [q]; exact margins) (enough q z)
  have l : cells a = rev (cells b) := funext fun x => funext fun z => e x z
  have w : cells b = rev (cells a) := congrArg rev l.symm
  have m := balance p i j (rate_nn r a) (rate_nn c b) (sum_small q hr hc ha hb e z y)
    (charge q hr g₁ ha l u t p) (charge q hc k₁ hb w v t p)
  rw [add_comm (rate r a)] at m
  exact (mul_le_mul_of_nonneg_right (add_le_add (cost_of_correct g₂ ha l)
    (cost_of_correct k₂ hb w)) (sq_nonneg _)).trans m

end MIPStar.GapFormal.Dim17.Plane
end

/-! costdirections.tex. Translate along a fixed direction without changing the law. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)

/-- Translate a point along the specified slope (sec:directions). -/
def shift (x : Point F) (s t : F) := x+t • direction s

omit [Fintype F] in
/-- Translations in a single direction add (sec:directions). -/
lemma twice (x : Point F) (s t u : F) :
    shift (shift x s t) s u = shift x s (t+u) := by
  rw [shift,shift,shift,add_smul,add_assoc]

omit [Fintype F] in
/-- Translations along different directions commute (sec:directions). -/
lemma other (x : Point F) (s t u v : F) :
    shift (shift x s t) u v = shift (shift x u v) s t := by
  unfold shift
  exact add_right_comm ..

omit [Fintype F] in
/-- Translate by moving the parameter on the same named line (sec:directions). -/
lemma run_shift (x : Point F) (s t : F) :
    shift x s t = run (name x s) (x 0+t) := by
  unfold shift
  conv_lhs => lhs; rw [← line_point x s]
  rw [run,run,Curve.slope,add_smul,add_assoc]

omit [Fintype F] in
/-- A translation preserves the name of its line (sec:directions). -/
lemma same_name (x : Point F) (s t : F) : name (shift x s t) s = name x s := by
  rw [run_shift]
  simpa only [Curve.slope] using point_line (name x s) (x 0+t)

/-- Average a scalar function along a translated direction (sec:directions). -/
def along (f : Point F → ℝ) (s : F) (x : Point F) := (Par).E fun t => f (shift x s t)

/-- The line mean is invariant under translations on its line (sec:directions). -/
lemma along_const (f : Point F → ℝ) (s : F) (x : Point F) (t : F) :
    along f s (shift x s t) = along f s x := by
  simp only [along,twice]
  exact uniform_equiv (Equiv.addLeft t) (fun u => f (shift x s u))

/-- Translation preserves the uniform point measure (sec:directions). -/
lemma preserved (f : Point F → ℝ) (s t : F) :
    (Pts).E (fun x => f (shift x s t)) = (Pts).E f :=
  uniform_equiv (Equiv.addRight (t • direction s)) f

/-- Averaging along a direction preserves the uniform mean (sec:directions). -/
lemma along_E (f : Point F → ℝ) (s : F) : (Pts).E (along f s) = (Pts).E f := by
  unfold along
  rw [Draw.flip]
  simp only [preserved,Draw.const]

end MIPStar.GapFormal.Dim17.Correction
end
