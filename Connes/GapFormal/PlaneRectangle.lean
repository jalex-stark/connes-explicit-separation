import Connes.GapFormal.PlaneAsymmetric

/-! costdirections.tex, eq:contract. Mean discrepancy on two oriented slices. -/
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

section

/-- Field-valued table indexed by two field coordinates. -/
abbrev Grid (F : Type) := F → F → F
/-- Exchange the two grid coordinates. -/
def rev {X : Type} (f : F → F → X) := fun x y => f y x
/-- Evaluate each polynomial along its row. -/
def cells (r : F → F[X]) : Grid F := fun x y => (r y).eval x

omit [Fintype F] [Field F] in
/-- Reversing the coordinates twice recovers the grid. -/
lemma twice {X : Type} (f : F → F → X) : rev (rev f) = f := rfl

/-- Mean discrepancy on one row. -/
def cost (f g : Grid F) (y : F) := (μ).E fun x => Grove.Decode.miss (f x y) (g x y)
/-- Overall discrepancy between two grids. -/
def gap (f g : Grid F) := (μ).E (cost f g)
/-- Indicator that the two row polynomials differ. -/
def cuts (r s : F → F[X]) (y : F) := Grove.Decode.miss (r y) (s y)
/-- Fraction of rows with different polynomial answers. -/
def rate (r s : F → F[X]) := (μ).E (cuts r s)

variable (f g k : Grid F)
/-- Row discrepancy is nonnegative. -/
lemma cost_nn (y : F) : 0 ≤ cost f g y := (μ).nn fun _ => miss_nn _ _
/-- Grid discrepancy is nonnegative. -/
lemma gap_nn : 0 ≤ gap f g := (μ).nn (cost_nn f g)
/-- Grid discrepancy is at most one. -/
lemma gap_cap : gap f g ≤ 1 := by
  refine ((μ).mono ?_).trans ((μ).const 1).le
  intro y
  exact ((μ).mono fun x => miss_cap (f x y) (g x y)).trans ((μ).const 1).le

/-- Exchanging the grids preserves each row cost. -/
lemma cost_symm : cost f g = cost g f :=
  funext fun _ => (μ).cong fun _ => miss_swap _ _

/-- Row costs obey the triangle inequality. -/
lemma cost_tri (y : F) : cost f k y ≤ cost f g y + cost g k y := by
  unfold cost
  rw [← Draw.add]
  exact (μ).mono fun _ => miss_tri _ _ _

/-- Exchanging the grids preserves their discrepancy. -/
lemma gap_symm : gap f g = gap g f := by rw [gap,cost_symm]; rfl

/-- Reversing both grids preserves discrepancy. -/
lemma gap_rev : gap (rev f) (rev g) = gap f g :=
  (μ).flip (μ) (fun x y => Grove.Decode.miss (f x y) (g x y))

/-- Grid discrepancy satisfies the triangle inequality. -/
lemma gap_tri : gap f k ≤ gap f g + gap g k := by
  unfold gap
  rw [← Draw.add]
  exact (μ).mono (cost_tri f g k)

end

/-! costlines.tex. Uniform rates of grid and slice disagreement (sec:planes). -/
local notation "δ₀" => Grove.Decode.miss

/-- Express uniform mismatch as the fraction of disagreeing inputs. -/
lemma card_miss {A B : Type} [Fintype A] [Nonempty A] [DecidableEq B] (f g : A → B) :
    (Draw.uniform A).E (fun x => δ₀ (f x) (g x)) =
      (#{x | f x ≠ g x} : ℝ) / Fintype.card A := by
  have k (x : A) : δ₀ (f x) (g x) = if f x ≠ g x then 1 else 0 := by
    by_cases h : f x = g x <;> simp [Grove.Decode.miss,h]
  simp only [Draw.E,Draw.uniform,k,← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_eq_inv_mul]

/-- Compute the grid discrepancy from the number of bad cells. -/
lemma bad_rate (r c : F → F[X]) :
    gap (cells r) (rev (cells c)) = (#(bad r c):ℝ) / (Fintype.card F:ℝ)^2 := by
  have i := card_miss (fun z : F × F => (r z.2).eval z.1)
    (fun z => (c z.1).eval z.2)
  rw [uniform_prod,Fintype.card_prod,Nat.cast_mul,← pow_two,Draw.flip] at i
  exact i

/-- Compute the differing row rate from the exceptional set. -/
lemma rate_eq (r s : F → F[X]) :
    rate r s = (#(exceptional r s):ℝ)/Fintype.card F := card_miss r s

/-- The exceptional row rate is nonnegative. -/
lemma rate_nn (r s : F → F[X]) : 0 ≤ rate r s := (μ).nn fun _ => miss_nn _ _

/-! Relative distance of two univariate polynomial words (sec:planes). -/

/-- Minimum relative distance from the polynomial degree bound. -/
def sep (F : Type) [Fintype F] (d : ℕ) : ℝ := 1 - (d:ℝ)/Fintype.card F

/-- The relative distance parameter is at most one. -/
lemma sep_le (F : Type) [Fintype F] (d : ℕ) : sep F d ≤ 1 :=
  sub_le_self _ (by positivity)

/-- Distinct bounded polynomials differ on at least the required fraction. -/
lemma far {p q : F[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (h : p ≠ q) :
    sep F d ≤ (μ).E (fun t => δ₀ (p.eval t) (q.eval t)) := by
  have z := root_set (sub_ne_zero.mpr h)
    ((natDegree_sub_le p q).trans (max_le hp hq))
  have k (t : F) : δ₀ (p.eval t) (q.eval t) =
      1-(if (p-q).eval t = 0 then 1 else 0) := by
    by_cases e : p.eval t = q.eval t <;>
      simp [Grove.Decode.miss,e,eval_sub,sub_eq_zero]
  simp only [k,Draw.sub,Draw.const,sep]
  apply sub_le_sub_left
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast z) (by positivity)

/-- A different polynomial row incurs the relative distance on that row. -/
lemma separation {r s : F → F[X]} (hr : Bounds d r) (hs : Bounds d s) (y : F) :
    sep F d * cuts r s y ≤ cost (cells r) (cells s) y := by
  unfold cuts Grove.Decode.miss
  split
  · rw [mul_zero]; exact cost_nn _ _ _
  next h =>
    rw [mul_one]
    exact far (hr y) (hs y) h

/-! Pay at most one on each exceptional slice. -/
section
variable (r s : F → F[X])

omit [Fintype F] in
/-- A cell discrepancy requires different row polynomials. -/
lemma cell_le (x y : F) : δ₀ (cells r x y) (cells s x y) ≤ cuts r s y := by
  by_cases h : r y = s y
  · simp [cells,cuts,Grove.Decode.miss,h]
  have e : cuts r s y = 1 := if_neg h
  rw [e]
  exact miss_cap _ _

/-- Grid disagreement is at most the exceptional row rate. -/
lemma gap_rate : gap (cells r) (cells s) ≤ rate r s :=
  (μ).mono fun y => ((μ).mono fun x => cell_le r s x y).trans ((μ).const _).le

/-- Bound any transverse slice cost by the exceptional row rate. -/
lemma cross_cost (y : F) :
    cost (rev (cells r)) (rev (cells s)) y ≤ rate r s :=
  (μ).mono fun x => cell_le r s y x

/-- Charge differing row rates to grid discrepancy through relative distance. -/
lemma separated (hr : Bounds d r) (hs : Bounds d s) :
    sep F d * rate r s ≤ gap (cells r) (cells s) := by
  rw [rate,← Draw.scale]
  exact (μ).mono (separation hr hs)

end

/-! Count the two rectangles with exactly one incorrect report (sec:planes). -/

/-- Pay for two individual mismatches by their disagreement and the joint error. -/
lemma miss_combined {A : Type} (x y z : A) :
    δ₀ x z + δ₀ y z ≤ δ₀ x y + 2*(δ₀ x z*δ₀ y z) := by
  by_cases h : x = z
  · subst x; rw [miss_swap y z]; simp [Grove.Decode.miss]
  by_cases k : y = z
  · subst y; simp [Grove.Decode.miss]
  have v : δ₀ x z = 1 := if_neg h
  have w : δ₀ y z = 1 := if_neg k
  rw [v,w]
  linarith only [miss_nn x y]

variable {r c s t : F → F[X]} (e : ∀ x y, cells s x y = cells t y x)
include e

omit [Fintype F] in
/-- Apply the two-mismatch bound to one cell using exceptional rows and columns. -/
lemma rectangle_cell (x y : F) :
    δ₀ (cells r x y) (cells s x y) + δ₀ (cells c y x) (cells t y x) ≤
    δ₀ (cells r x y) (cells c y x) + 2*(cuts r s y * cuts c t x) := by
  have k := mul_le_mul (cell_le r s x y) (cell_le c t y x) (miss_nn _ _) (miss_nn _ _)
  rw [e] at k ⊢
  exact (miss_combined _ _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left k (by norm_num)))

/-- Average the rectangle estimate over independent grid coordinates. -/
lemma rectangle :
    gap (cells r) (cells s)+gap (cells c) (cells t) ≤
    gap (cells r) (rev (cells c))+2*(rate r s*rate c t) := by
  have h := (μ).mono fun y => (μ).mono fun x =>
    rectangle_cell (r:=r) (c:=c) e x y
  simp only [Draw.add,Draw.scale,Draw.scale'] at h
  rw [← gap_rev (cells c) (cells t)]
  exact h

end MIPStar.GapFormal.ScalePrice.Plane
