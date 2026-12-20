import Connes.GapFormal.MarchEnlarge

/-! costshift.tex. The estimate inside a single mirror outcome. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part

/-- Combine the wrong-question cost with the two root charges (sec:freegame). -/
lemma spend {a b c s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b+a ≤ 9*s) (h' : c ≤ 2*t) :
    b+(√a+√c)^2 ≤ (√(9*s)+√(2*t))^2 := by
  have hs : 0 ≤ 9*s := (add_nonneg hb ha).trans h
  have ht := hc.trans h'
  have e := mul_le_mul (sqrt_le_sqrt (show a ≤ 9*s by linarith only [hb,h]))
    (sqrt_le_sqrt h') (sqrt_nonneg _) (sqrt_nonneg _)
  rw [add_sq,add_sq,sq_sqrt ha,sq_sqrt hc,sq_sqrt hs,sq_sqrt ht]
  linarith only [e,h,h']

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

/-- Mean sum of signed comparison costs over the questions (sec:freegame). -/
def energy := (U V).E fun k => ∑ q, N₂ (cost K J X v q k)

omit [DecidableEq V] in
/-- Signed comparison energy is nonnegative (sec:freegame). -/
lemma energy_nn : 0 ≤ energy K J X v :=
  Draw.nn _ (fun _ => sum_nonneg fun _ _ => sq_nonnegative _)

/-- Split one specified entry off a finite sum (sec:freegame). -/
lemma separate (f : Q → ℝ) (x : Q) :
    ∑ q, f q = (∑ q, if q = x then 0 else f q) + f x := by
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq' x f]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp

omit [DecidableEq V] in
/-- Separate outside-question mass from the designated signed comparison (sec:freegame). -/
lemma energy_le :
    energy K J X v ≤ 4*other (group J Prod.fst) v z.1 +
      (U V).E (fun k => N₂ (cost K J X v z.1 k)) := by
  rw [energy,← Draw.const (U V) (4*_),← Draw.add]
  refine Draw.mono _ fun k => ?_
  rw [separate _ z.1]
  exact add_le_add (outside K J X v z k) le_rfl

/-- Bound local energy by missed reference mass and auxiliary failures (sec:freegame). -/
theorem local_bound :
    energy K J X v ≤ (√(9*other J v z)+√(2*aux K J X v z))^2 := by
  have h := average (U V) (fun k u => X.E u *ᵥ cost K J X v z.1 k) (piece K J X v z)
  simp only [total] at h
  refine (energy_le K J X v z).trans ?_
  refine (add_le_add le_rfl (sqrt_le_iff.mp h).2).trans ?_
  exact spend (Draw.nn _ (fun _ => sum_nonneg fun _ _ => sq_nonnegative _))
    (mul_nonneg (by norm_num) (other_nn _ _ _))
    (Draw.nn _ (fun _ => sum_nonneg fun _ _ => sq_nonnegative _))
    (three K J X v z) (enlarge K J X v z)

#print axioms local_bound
end MIPStar.GapFormal.ScalePrice.Travel
