import Connes.GapFormal.JointImage

/-! Dinur/paper/costmoving.tex, eq:dispmass. Total fluctuation about
the midpoint, and the cost of displacing it from a fixed vector. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1200000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s t k c : ℝ}
  (L : Family p ι) (R : Family q ι)

/-- Midpoint of the two marginal vector means (eq:dispmass). -/
def center := p.center q L.U R.U
/-- Sum of both mean square distances from the proposed center (eq:dispmass). -/
def spread (C : ι → ℂ) := p.spread L.U C + q.spread R.U C
/-- Total spread about the midpoint (eq:dispmass). -/
def total := spread L R (center L R)

/-- The midpoint spread is nonnegative (eq:dispmass). -/
lemma total_nn : 0 ≤ total L R :=
  add_nonneg (p.spread_nn ..) (q.spread_nn ..)

/-- Subtract twice the midpoint energy from the sum of raw moments (eq:dispmass). -/
lemma total_eq : total L R = p.E (fun x => N₂ (L.U x))+q.E (fun y => N₂ (R.U y)) -
    2*N₂ (center L R) := by
  have h := p.center_eq q L.U R.U
  unfold Draw.variation at h
  unfold total spread center
  linarith only [h]

/-- Separate marginal variances from the mismatch of the two means (eq:dispmass). -/
lemma total_var : total L R =
    var p L.U+var q R.U + N₂ (p.mean L.U-q.mean R.U)/2 := by
  rw [total_eq,center,Draw.center,sq_scale,sq_plus,var,var,sq_sub]
  ring

/-- The midpoint spread covers both marginal variances (eq:dispmass). -/
lemma var_bound : var p L.U + var q R.U ≤ total L R := by
  rw [total_var]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonnegative _) (by norm_num))

/-- Moving away from the midpoint costs twice the squared displacement (eq:dispmass). -/
lemma spread_eq (C : ι → ℂ) : spread L R C = total L R + 2*N₂ (C-center L R) := by
  have h := p.polarize q L.U R.U C
  rw [Draw.variation,sq_sub,ip_sym _ C] at h
  rw [total_eq,sq_sub]
  unfold center spread
  linarith only [h]

/-- Correlation bounds the fluctuation of the two one-question arrays (eq:dispmass). -/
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

/-- Apply the weighted triangle estimate to a moving vector and its error (eq:dispmass). -/
private lemma move_triangle {a b : ι → ℂ} {d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : N₂ a ≤ c*d) : N₂ (a+b) ≤ (1+c)*(d+N₂ b) := by
  have hb := sq_nonnegative b
  have he : 2*ip a b ≤ d+c*N₂ b := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (d-c*N₂ b),cauchy a b,mul_le_mul_of_nonneg_right h hb]
  rw [sq_plus]
  linarith only [he,h]

/-- The same choice works for every comparison vector (eq:dispmass). -/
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

#print axioms covered
#print axioms displacement
end MIPStar.GapFormal.Moving
