import Connes.GapFormal.PlaneRectangle

/-! costdirections.tex. Integer parameters of the asymmetric locator for degree 14 (sec:directions). -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {a b d m n : ℕ}
open Signal (Draw)
open Grove.Decode SumTest

variable [Fintype F]
local notation "μ" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

section

/-- Discrepancy threshold for the plane contraction. -/
def cutoff : ℝ := 207/1000
/-- Chosen lower bound on half the polynomial relative distance. -/
def ell : ℝ := 4999/10000

/-- The plane threshold is positive. -/
lemma cutoff_pos : 0 < cutoff := by norm_num [cutoff]
/-- Verify the quadratic separation of the two threshold parameters. -/
lemma ellipse : cutoff+cutoff^2 < ell^2 := by norm_num [cutoff,ell]

/-- Check the asymmetric dimension margins at the chosen degree and field size. -/
lemma margins : Margin 262144 116654 249036 14 := by constructor <;> norm_num

variable (q : Fintype.card F = 2^18)
include q

omit [Field F] in
/-- The field size gives the required relative distance. -/
lemma relative : 2*ell ≤ sep F 14 := by norm_num [sep,ell,q]

/-- The low-discrepancy case leaves enough locator coefficients. -/
lemma enough {r c : F → F[X]}
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) :
    #(bad r c) < (116654+1)*(249036+1) := by
  rw [bad_rate,q] at h
  have t : (#(bad r c):ℝ) < (116654+1)*(249036+1) := by
    norm_num [cutoff] at h
    linarith only [h]
  exact_mod_cast t

/-- Bound the exceptional rate on the shorter side of the locator. -/
lemma short_side {r s : F → F[X]} (h : #(exceptional r s) ≤ 116654) : rate r s ≤ ell := by
  rw [rate_eq,q]
  have i : (#(exceptional r s):ℝ) ≤ 116654 := by exact_mod_cast h
  norm_num [ell]
  linarith only [i]

end

/-! costdirections.tex, eq:contract. Both exceptional lists together. -/
section

/-- Bound the sum of the two rates from the rectangle inequality. -/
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

/-- Control both lists of exceptional slices simultaneously. -/
lemma sum_small (hr : Bounds 14 r) (hc : Bounds 14 c)
    (hs : Bounds 14 s) (ht : Bounds 14 t) (e : ∀ x y, cells s x y = cells t y x)
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) (j : #(exceptional c t) ≤ 116654) :
    rate r s + rate c t ≤ 2*(ell-cutoff) := by
  refine rate_bound ?_ (short_side q j)
  have i := mul_le_mul_of_nonneg_right (relative q) (add_nonneg (rate_nn r s) (rate_nn c t))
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
lemma slice_error (q : Fintype.card F = 2^18) (hr : Bounds 14 r)
    (h : Nearest 14 f (cells r))
    (hs : Bounds 14 s) (e : cells s = rev (cells t)) {y : F} (z : r y ≠ s y) :
    ell-rate c t ≤ cost f (rev (cells c)) y := by
  have k : sep F 14 ≤ cost (cells r) (cells s) y := far (hr y) (hs y) z
  have a := cost_tri (cells r) f (cells s) y
  rw [cost_symm (cells r) f] at a
  have b := cost_tri f (rev (cells c)) (cells s) y
  have j := h.le _ (fits_cells hs) y
  rw [e] at k a b j
  linarith only [k,a,b,j,cross_cost c t y,relative q]

/-- Use squared deviations of row costs to pay for exceptional rows. -/
theorem charge (q : Fintype.card F = 2^18) (hr : Bounds 14 r) (h : Nearest 14 f (cells r))
    (hs : Bounds 14 s) (e : cells s = rev (cells t)) (u v : ℝ) (p : 0 ≤ v) :
    rate r s * (2*v*(ell-rate c t-u)-v^2) ≤ dev f (rev (cells c)) u := by
  rw [rate,← Draw.scale']
  apply (μ).mono
  intro y
  by_cases z : r y = s y
  · rw [show cuts r s y = 0 from if_pos z,zero_mul]; exact sq_nonneg _
  rw [show cuts r s y = 1 from if_neg z,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (slice_error (c:=c) q hr h hs e z) p,
    sq_nonneg (cost f (rev (cells c)) y-u-v)]

end

/-! Completing the pair of scalar deviation estimates. -/
section
variable {x y a₁ b₁ u v t : ℝ}

/-- Combine the two orientation bounds under the small-rate condition (sec:directions). -/
lemma balance (p : 0 ≤ t) (k : u ≤ cutoff-t) (l : v ≤ cutoff-t) (i : 0 ≤ x)
    (j : 0 ≤ y) (g : x+y ≤ 2*(ell-cutoff))
    (e : x*(2*t*(ell-y-u)-t^2) ≤ a₁) (f : y*(2*t*(ell-x-v)-t^2) ≤ b₁) :
    (x+y)*t^2 ≤ a₁+b₁ := by
  have m := mul_nonneg (mul_nonneg p (add_nonneg i j)) (sub_nonneg.mpr g)
  linarith only [m,e,f,mul_nonneg p (sq_nonneg (x-y)),
    mul_nonneg (mul_nonneg i p) (sub_nonneg.mpr k),
    mul_nonneg (mul_nonneg j p) (sub_nonneg.mpr l)]

/-- Cover both possible unit errors in the large-discrepancy case (sec:directions). -/
lemma large (p : 0 ≤ t) (k : u ≤ cutoff-t) (l : v ≤ cutoff-t)
    (i : (x-u)^2 ≤ a₁) (j : (y-v)^2 ≤ b₁) (h : 2*cutoff ≤ x+y) :
    2*t^2 ≤ a₁+b₁ := by
  have e : 2*t ≤ x-u+(y-v) := by linarith only [k,l,h]
  linarith only [i,j,sq_nonneg (x-u-(y-v)),pow_le_pow_left₀
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p) e 2]

end

/-! One plane, including the large-discrepancy case. -/
variable {f g k H J : Grid F} {t u v : ℝ}

/-- Bound the cost of correcting the opposite approximation by its exceptional rate. -/
lemma cost_of_correct {c r s : F → F[X]} (h : Nearest 14 (rev (cells c)) H)
    (hs : Bounds 14 s) (e : cells s = rev (cells r)) :
    gap (rev (cells c)) H ≤ rate c r := by
  have i := h.mean (fits_cells hs)
  rw [e,gap_rev] at i
  exact i.trans (gap_rate c r)

/-- Control both second corrections on a plane by first-step squared deviations. -/
theorem contract (q : Fintype.card F = 2^18) (g₁ : Nearest 14 f g)
    (k₁ : Nearest 14 (rev f) k) (g₂ : Nearest 14 (rev k) H)
    (k₂ : Nearest 14 (rev g) J) (p : 0 ≤ t) (i : u ≤ cutoff-t) (j : v ≤ cutoff-t) :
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
open Plane Polynomial Polynomial.Bivariate
open scoped Polynomial
local notation "μ" => (Draw.uniform F)

section

/-- Threshold for the degree 459 plane contraction. -/
def cutoff : ℝ := 206/1000
/-- Lower bound on half the raw polynomial separation. -/
def ell : ℝ := 499/1000

/-- The raw threshold is positive. -/
lemma cutoff_pos : 0 < cutoff := by norm_num [cutoff]
/-- Verify the separation inequality at the raw threshold. -/
lemma ellipse : cutoff+cutoff^2 < ell^2 := by norm_num [cutoff,ell]

/-- Check the locator dimensions for degree 459. -/
lemma margins : Margin 262144 116654 249036 459 := by constructor <;> norm_num

section
variable (q : Fintype.card F = 2^18)
include q

omit [Field F] in
/-- The degree and field size give the required relative distance. -/
lemma relative : 2*ell ≤ sep F 459 := by norm_num [sep,ell,q]

/-- The raw small-error case fits the locator dimensions. -/
lemma enough {r c : F → F[X]}
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) :
    #(bad r c) < (116654+1)*(249036+1) := by
  rw [bad_rate,q] at h
  have t : (#(bad r c):ℝ) < (116654+1)*(249036+1) := by
    norm_num [cutoff] at h
    linarith only [h]
  exact_mod_cast t

/-- Bound the exceptional fraction for the shorter locator dimension. -/
lemma short_side {r s : F → F[X]} (h : #(exceptional r s) ≤ 116654) : rate r s ≤ ell := by
  rw [rate_eq,q]
  have i : (#(exceptional r s):ℝ) ≤ 116654 := by exact_mod_cast h
  norm_num [ell]
  linarith only [i]

end

/-- Combine the scalar exceptional rate inequalities. -/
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

/-- Bound the sum of exceptional fractions for both orientations. -/
lemma sum_small (hr : Bounds 459 r) (hc : Bounds 459 c)
    (hs : Bounds 459 s) (ht : Bounds 459 t) (e : ∀ x y, cells s x y = cells t y x)
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) (j : #(exceptional c t) ≤ 116654) :
    rate r s + rate c t ≤ 2*(ell-cutoff) := by
  refine rate_bound ?_ (short_side q j)
  have i := mul_le_mul_of_nonneg_right (relative q) (add_nonneg (rate_nn r s) (rate_nn c t))
  linarith only [i,separated _ _ hr hs,separated _ _ hc ht,rectangle (r:=r) (c:=c) e,h]

end

/-! costdirections.tex eq:contract. Paired contraction for the first-game grid. -/

section
variable {f : Grid F} {r c s t : F → F[X]}

/-- A wrong raw row forces a transverse error. -/
lemma slice_error (q : Fintype.card F = 2^18) (hr : Bounds 459 r)
    (h : Nearest 459 f (cells r))
    (hs : Bounds 459 s) (e : cells s = rev (cells t)) {y : F} (z : r y ≠ s y) :
    ell-rate c t ≤ cost f (rev (cells c)) y := by
  have k : sep F 459 ≤ cost (cells r) (cells s) y := far (hr y) (hs y) z
  have a := cost_tri (cells r) f (cells s) y
  rw [cost_symm (cells r) f] at a
  have b := cost_tri f (rev (cells c)) (cells s) y
  have j := h.le _ (fits_cells hs) y
  rw [e] at k a b j
  linarith only [k,a,b,j,cross_cost c t y,relative q]

/-- Charge exceptional raw rows to squared deviations. -/
theorem charge (q : Fintype.card F = 2^18) (hr : Bounds 459 r) (h : Nearest 459 f (cells r))
    (hs : Bounds 459 s) (e : cells s = rev (cells t)) (u v : ℝ) (p : 0 ≤ v) :
    rate r s * (2*v*(ell-rate c t-u)-v^2) ≤ dev f (rev (cells c)) u := by
  rw [rate,← Draw.scale']
  apply (μ).mono
  intro y
  by_cases z : r y = s y
  · rw [show cuts r s y = 0 from if_pos z,zero_mul]; exact sq_nonneg _
  rw [show cuts r s y = 1 from if_neg z,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (slice_error (c:=c) q hr h hs e z) p,
    sq_nonneg (cost f (rev (cells c)) y-u-v)]

end

section
variable {x y a₁ b₁ u v t : ℝ}

/-- Combine both orientation costs at the raw separation. -/
lemma balance (p : 0 ≤ t) (k : u ≤ cutoff-t) (l : v ≤ cutoff-t) (i : 0 ≤ x)
    (j : 0 ≤ y) (g : x+y ≤ 2*(ell-cutoff))
    (e : x*(2*t*(ell-y-u)-t^2) ≤ a₁) (f : y*(2*t*(ell-x-v)-t^2) ≤ b₁) :
    (x+y)*t^2 ≤ a₁+b₁ := by
  have m := mul_nonneg (mul_nonneg p (add_nonneg i j)) (sub_nonneg.mpr g)
  linarith only [m,e,f,mul_nonneg p (sq_nonneg (x-y)),
    mul_nonneg (mul_nonneg i p) (sub_nonneg.mpr k),
    mul_nonneg (mul_nonneg j p) (sub_nonneg.mpr l)]

/-- Cover both unit errors when grid discrepancy is large. -/
lemma large (p : 0 ≤ t) (k : u ≤ cutoff-t) (l : v ≤ cutoff-t)
    (i : (x-u)^2 ≤ a₁) (j : (y-v)^2 ≤ b₁) (h : 2*cutoff ≤ x+y) :
    2*t^2 ≤ a₁+b₁ := by
  have e : 2*t ≤ x-u+(y-v) := by linarith only [k,l,h]
  linarith only [i,j,sq_nonneg (x-u-(y-v)),pow_le_pow_left₀
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p) e 2]

end

section
variable {f g k H J : Grid F} {t u v : ℝ}

/-- Estimate the nearest correction using the exceptional fraction. -/
lemma cost_of_correct {c r s : F → F[X]} (h : Nearest 459 (rev (cells c)) H)
    (hs : Bounds 459 s) (e : cells s = rev (cells r)) :
    gap (rev (cells c)) H ≤ rate c r := by
  have i := h.mean (fits_cells hs)
  rw [e,gap_rev] at i
  exact i.trans (gap_rate c r)

/-- Obtain the plane contraction with the degree 459 margins. -/
theorem contract (q : Fintype.card F = 2^18) (g₁ : Nearest 459 f g)
    (k₁ : Nearest 459 (rev f) k) (g₂ : Nearest 459 (rev k) H)
    (k₂ : Nearest 459 (rev g) J) (p : 0 ≤ t) (i : u ≤ cutoff-t) (j : v ≤ cutoff-t) :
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

end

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
