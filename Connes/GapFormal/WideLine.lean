import Connes.GapFormal.PlaneRectangle

/-! costdirections.tex. Plane contraction from the asymmetric locator (sec:directions). -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {a b d m n : ℕ}
open Signal (Draw)
open Grove.Decode SumTest

variable [Fintype F]
local notation "μ" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

/-- The two direction tests have a common field and locator size. Only the degree,
discrepancy threshold and lower bound on half the relative distance change. -/
structure Limits (d : ℕ) (cap ell : ℝ) : Prop where
  margins : Margin 262144 116654 249036 d
  relative : 2*ell ≤ 1 - (d:ℝ)/2^18
  rows : 116654/2^18 ≤ ell
  cells : 2*cap * 262144^2 ≤ (116654+1)*(249036+1)
  ellipse : cap+cap^2 < ell^2

/-- Discrepancy threshold for the degree 14 direction test. -/
def cutoff : ℝ := 207/1000

lemma limits : Limits 14 cutoff (4999/10000) := by
  constructor
  · constructor <;> norm_num
  all_goals norm_num [cutoff]

variable {cap ell : ℝ}

section
variable (q : Fintype.card F = 2^18)
include q

omit [Field F] in
/-- The field size gives the required relative distance. -/
lemma relative (L : Limits d cap ell) : 2*ell ≤ sep F d := by
  simpa only [sep,q,Nat.cast_pow,Nat.cast_ofNat] using L.relative

/-- The low-discrepancy case leaves enough locator coefficients. -/
lemma enough (L : Limits d cap ell) {r c : F → F[X]}
    (h : gap (cells r) (rev (cells c)) < 2*cap) :
    #(bad r c) < (116654+1)*(249036+1) := by
  rw [bad_rate,q] at h
  norm_num at h
  have t : (#(bad r c):ℝ) < (116654+1)*(249036+1) := by linarith only [h,L.cells]
  exact_mod_cast t

/-- Bound the exceptional rate on the shorter side of the locator. -/
lemma short_side (L : Limits d cap ell) {r s : F → F[X]}
    (h : #(exceptional r s) ≤ 116654) : rate r s ≤ ell := by
  rw [rate_eq,q]
  exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h : (#(exceptional r s):ℝ) ≤ 116654)
    (by positivity)) (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using L.rows)

end

/-! costdirections.tex, eq:contract. Both exceptional lists together. -/
section

/-- Bound the sum of the two rates from the rectangle inequality. -/
lemma rate_bound (L : Limits d cap ell) {x y : ℝ} (h : 2*ell*(x+y)-2*(x*y) ≤ 2*cap) (k : y ≤ ell) :
    x+y ≤ 2*(ell-cap) := by
  have p : x < ell := by
    by_contra! z
    linarith only [h,L.ellipse,sq_nonneg cap,mul_nonneg
      (sub_nonneg.mpr z) (sub_nonneg.mpr k)]
  by_contra! z
  have i : 0 ≤ ell-(x+y)/2 := by linarith only [k,p]
  have j : ell-(x+y)/2 ≤ cap := by linarith only [z]
  linarith only [h,L.ellipse,sq_nonneg (x-y),pow_le_pow_left₀ i j 2]

variable {r s c t : F → F[X]} (q : Fintype.card F = 2^18)
include q

/-- Control both lists of exceptional slices simultaneously. -/
lemma sum_small (L : Limits d cap ell) (hr : Bounds d r) (hc : Bounds d c)
    (hs : Bounds d s) (ht : Bounds d t) (e : ∀ x y, cells s x y = cells t y x)
    (h : gap (cells r) (rev (cells c)) < 2*cap) (j : #(exceptional c t) ≤ 116654) :
    rate r s + rate c t ≤ 2*(ell-cap) := by
  refine rate_bound L ?_ (short_side q L j)
  have i := mul_le_mul_of_nonneg_right (relative q L) (add_nonneg (rate_nn r s) (rate_nn c t))
  linarith only [i,separated _ _ hr hs,separated _ _ hc ht,rectangle (r:=r) (c:=c) e,h]

end

/-! Nearest rows and their weighted correction costs (sec:directions). -/
section

/-- Require every row to represent a function of bounded degree. -/
def Fits (d : ℕ) (g : Grid F) := ∀ y, Degree d (fun x => g x y)

/-- Select a nearest bounded-degree row separately on each slice. -/
structure Nearest (d : ℕ) (f g : Grid F) : Prop where
  fits : Fits d g
  le : ∀ k, Fits d k → ∀ y, cost f g y ≤ cost f k y

variable {f g k : Grid F}

omit [Fintype F] in
/-- Represent a grid with bounded row degree by a family of polynomials. -/
lemma represent (h : Fits d g) : ∃ r, Bounds d r ∧ g = cells r := by
  unfold Fits Degree at h
  choose r hr e using h
  exact ⟨r,hr,funext fun x => funext fun y => (e y x).symm⟩

omit [Fintype F] in
/-- A bounded polynomial family gives a legal row grid. -/
lemma fits_cells {r : F → F[X]} (h : Bounds d r) : Fits d (cells r) :=
  fun y => ⟨r y,h y,fun _ => rfl⟩

/-- Slice-wise nearest choice minimizes total grid discrepancy. -/
lemma Nearest.mean (h : Nearest d f g) (t : Fits d k) : gap f g ≤ gap f k :=
  (μ).mono (h.le k t)

/-- Mean squared deviation of the row costs from a given center. -/
def dev (f g : Grid F) (e : ℝ) := (μ).E fun y => (cost f g y-e)^2

/-- The squared deviation of the mean is at most the mean squared deviation. -/
lemma dev_mean (f g : Grid F) (e : ℝ) : (gap f g-e)^2 ≤ dev f g e := by
  have i := sub_nonneg.mp (variance_pos (μ) (fun y => cost f g y-e))
  rw [Draw.sub,Draw.const] at i
  exact i

end

/-! Pay a squared deviation on exceptional rows. -/
section
variable {f : Grid F} {r c s t : F → F[X]}

/-- On each incorrect row the transverse approximation must pay a minimum cost. -/
lemma slice_error (L : Limits d cap ell) (q : Fintype.card F = 2^18) (hr : Bounds d r)
    (h : Nearest d f (cells r))
    (hs : Bounds d s) (e : cells s = rev (cells t)) {y : F} (z : r y ≠ s y) :
    ell-rate c t ≤ cost f (rev (cells c)) y := by
  have k : sep F d ≤ cost (cells r) (cells s) y := far (hr y) (hs y) z
  have a := cost_tri (cells r) f (cells s) y
  rw [cost_symm (cells r) f] at a
  have b := cost_tri f (rev (cells c)) (cells s) y
  have j := h.le _ (fits_cells hs) y
  rw [e] at k a b j
  linarith only [k,a,b,j,cross_cost c t y,relative q L]

/-- Use squared deviations of row costs to pay for exceptional rows. -/
theorem charge (L : Limits d cap ell) (q : Fintype.card F = 2^18) (hr : Bounds d r) (h : Nearest d f (cells r))
    (hs : Bounds d s) (e : cells s = rev (cells t)) (u v : ℝ) (p : 0 ≤ v) :
    rate r s * (2*v*(ell-rate c t-u)-v^2) ≤ dev f (rev (cells c)) u := by
  rw [rate,← Draw.scale']
  apply (μ).mono
  intro y
  by_cases z : r y = s y
  · rw [show cuts r s y = 0 from if_pos z,zero_mul]; exact sq_nonneg _
  rw [show cuts r s y = 1 from if_neg z,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (slice_error (c:=c) L q hr h hs e z) p,
    sq_nonneg (cost f (rev (cells c)) y-u-v)]

end

/-! Completing the pair of scalar deviation estimates. -/
section
variable {x y a₁ b₁ u v t : ℝ}

/-- Combine the two orientation bounds under the small-rate condition (sec:directions). -/
lemma balance (p : 0 ≤ t) (k : u ≤ cap-t) (l : v ≤ cap-t) (i : 0 ≤ x)
    (j : 0 ≤ y) (g : x+y ≤ 2*(ell-cap))
    (e : x*(2*t*(ell-y-u)-t^2) ≤ a₁) (f : y*(2*t*(ell-x-v)-t^2) ≤ b₁) :
    (x+y)*t^2 ≤ a₁+b₁ := by
  have m := mul_nonneg (mul_nonneg p (add_nonneg i j)) (sub_nonneg.mpr g)
  linarith only [m,e,f,mul_nonneg p (sq_nonneg (x-y)),
    mul_nonneg (mul_nonneg i p) (sub_nonneg.mpr k),
    mul_nonneg (mul_nonneg j p) (sub_nonneg.mpr l)]

/-- Cover both possible unit errors in the large-discrepancy case (sec:directions). -/
lemma large (p : 0 ≤ t) (k : u ≤ cap-t) (l : v ≤ cap-t)
    (i : (x-u)^2 ≤ a₁) (j : (y-v)^2 ≤ b₁) (h : 2*cap ≤ x+y) :
    2*t^2 ≤ a₁+b₁ := by
  have e : 2*t ≤ x-u+(y-v) := by linarith only [k,l,h]
  linarith only [i,j,sq_nonneg (x-u-(y-v)),pow_le_pow_left₀
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p) e 2]

end

/-! One plane, including the large-discrepancy case. -/
variable {f g k H J : Grid F} {t u v : ℝ}

/-- Bound the cost of correcting the opposite approximation by its exceptional rate. -/
lemma cost_of_correct {c r s : F → F[X]} (h : Nearest d (rev (cells c)) H)
    (hs : Bounds d s) (e : cells s = rev (cells r)) :
    gap (rev (cells c)) H ≤ rate c r := by
  have i := h.mean (fits_cells hs)
  rw [e,gap_rev] at i
  exact i.trans (gap_rate c r)

/-- Control both second corrections on a plane by first-step squared deviations. -/
theorem contract (L : Limits d cap ell) (q : Fintype.card F = 2^18) (g₁ : Nearest d f g)
    (k₁ : Nearest d (rev f) k) (g₂ : Nearest d (rev k) H)
    (k₂ : Nearest d (rev g) J) (p : 0 ≤ t) (i : u ≤ cap-t) (j : v ≤ cap-t) :
    (gap (rev k) H+gap (rev g) J)*t^2 ≤ dev f (rev k) u+dev (rev f) (rev g) v := by
  rcases le_or_gt (2*cap) (gap g (rev k)) with z|z
  · refine le_trans (mul_le_mul_of_nonneg_right (show gap (rev k) H+gap (rev g) J ≤ 2 by
      linarith only [gap_cap (rev k) H,gap_cap (rev g) J]) (sq_nonneg _)) ?_
    apply large p i j (dev_mean f (rev k) u) (dev_mean (rev f) (rev g) v)
    rw [gap_rev,gap_symm f g,add_comm]
    exact z.trans (gap_tri g f _)
  obtain ⟨r,hr,rfl⟩ := represent g₁.fits
  obtain ⟨c,hc,rfl⟩ := represent k₁.fits
  obtain ⟨a,b,ha,hb,e,_,y⟩ := asymmetric hr hc
    (by rw [q]; exact L.margins) (enough q L z)
  have l : cells a = rev (cells b) := funext fun x => funext fun z => e x z
  have w : cells b = rev (cells a) := congrArg rev l.symm
  have m := balance p i j (rate_nn r a) (rate_nn c b) (sum_small q L hr hc ha hb e z y)
    (charge L q hr g₁ ha l u t p) (charge L q hc k₁ hb w v t p)
  rw [add_comm (rate r a)] at m
  exact (mul_le_mul_of_nonneg_right (add_le_add (cost_of_correct g₂ ha l)
    (cost_of_correct k₂ hb w)) (sq_nonneg _)).trans m

end MIPStar.GapFormal.ScalePrice.Plane

/-! costdirections.tex eq:contract and costprofile.tex eq:asym for degree 459. -/
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

namespace Two

/-- Discrepancy threshold for the degree 459 direction test. -/
def cutoff : ℝ := 206/1000

lemma limits : Plane.Limits 459 cutoff (499/1000) := by
  constructor
  · constructor <;> norm_num
  all_goals norm_num [cutoff]

end Two

/-! costlines.tex sec:planes. Uniform parameterized affine lines, including zero directions. -/
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
local notation "Pts" => (Draw.uniform X)
local notation "Lns" => (Draw.uniform (X × X))
local notation "Dirs" => (Draw.uniform (X × F))

/-- Evaluate an affine line at the given parameter. -/
def run (w : X × X) (t : F) := w.1+t • w.2
/-- Name a parameterized line through a point using its direction and parameter. -/
def through (x : X) (s : X × F) := (x-s.2 • s.1,s.1)
/-- Translate a point by a multiple of a direction. -/
def shift (x s : X) (t : F) := x+t • s

omit [Fintype F] [Fintype X] in
/-- Two directional translations commute. -/
lemma other (x s : X) (t : F) (u : X) (v : F) :
    shift (shift x s t) u v = shift (shift x u v) s t := by
  unfold shift
  exact add_right_comm ..

/-- Identify a line with its values at two distinct parameters. -/
def toPair {i j : F} (k : i ≠ j) : X × X ≃ X × X where
  toFun w := (run w i,run w j)
  invFun p := let s := (j-i)⁻¹ • (p.2-p.1)
              (p.1-i • s,s)
  left_inv w := by
    have a : run w j-run w i = (j-i) • w.2 := by unfold run; rw [sub_smul]; abel
    change (run w i-i • (j-i)⁻¹ • (run w j-run w i),(j-i)⁻¹ • (run w j-run w i)) = w
    rw [a,inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm k)),run,add_sub_cancel_right]
  right_inv p := by
    let s := (j-i)⁻¹ • (p.2-p.1)
    have a : (j-i) • s = p.2-p.1 := smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm k)) _
    rw [sub_smul] at a
    change (p.1 - i • s + i • s,p.1 - i • s + j • s) = p
    have d : p.1 - i • s + j • s = p.2 := by
      rw [sub_add_eq_add_sub,add_sub_assoc,a]
      abel
    rw [sub_add_cancel,d]

omit [Fintype F] in
/-- Distinct parameters give independent uniform points on a uniform line. -/
lemma pair {i j : F} (k : i ≠ j) (g : X → X → ℝ) :
    (Lns).E (fun w => g (run w i) (run w j)) = (Pts).E (fun x => (Pts).E (g x)) :=
  (uniform_equiv (toPair k) (fun z : X × X => g z.1 z.2)).trans (uniform_prod _)

omit [Fintype F] in
/-- Each fixed parameter gives a uniform point. -/
lemma single (i : F) (g : X → ℝ) :
    (Lns).E (fun w => g (run w i)) = (Pts).E g := by
  rw [uniform_prod,Draw.flip]
  simp only [run,show ∀ s : X, (Pts).E (fun x => g (x+i • s)) = (Pts).E g from
    fun s => uniform_equiv (Equiv.addRight _) g,Draw.const]

/-- Sampling a line and parameter gives a uniform point. -/
lemma points (g : X → ℝ) :
    (Lns).E (fun w => (Par).E fun i => g (run w i)) = (Pts).E g := by
  rw [Draw.flip]
  simp only [single,Draw.const]

/-- Reindex the point-conditioned law by a uniform line and parameter. -/
lemma incident (g : X → (X × X) → F → ℝ) :
    (Pts).E (fun x => (Dirs).E (fun d => g x (through x d) d.2)) =
    (Lns).E (fun w => (Par).E (fun i => g (run w i) w i)) := by
  simp only [uniform_prod]
  rw [Draw.flip,Draw.flip (Pts) (Pts) (fun x s => (Par).E fun i => g (run (x,s) i) (x,s) i)]
  refine (Pts).cong fun s => ?_
  rw [Draw.flip,Draw.flip (Pts) (Par) (fun x i => g (run (x,s) i) (x,s) i)]
  refine (Par).cong fun i => ?_
  rw [← uniform_equiv (Equiv.addRight (i • s))]
  simp only [through,run,Equiv.coe_addRight,add_sub_cancel_right]

end MIPStar.GapFormal.ScalePrice.Wide
