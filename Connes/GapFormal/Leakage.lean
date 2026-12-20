import Connes.GapFormal.Regular

/-! Dinur/paper/costmoving.tex, exterior lower estimate. Use a square
with a prescribed shifted inverse and two correlation inequalities. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s : ℝ}

/-- The two families commute across players, at every pair of prompts (sec:moving). -/
def Opposite (L : Family p ι) (R : Family q ι) : Prop :=
  ∀ x y, L.P x*R.P y = R.P y*L.P x

variable {L : Family p ι} {R : Family q ι}

/-- Commutation across the two families is symmetric (sec:moving). -/
lemma Opposite.symm (h : Opposite L R) : Opposite R L := fun y x => (h x y).symm

/-- A left projection commutes with taking the right exterior component (sec:moving). -/
lemma Opposite.external (h : Opposite L R) (x : X) (y : Y) (a : ι → ℂ) :
    R.outside (L.applied a x) y = L.P x *ᵥ R.outside a y := by
  simp only [Family.outside,Family.applied,mulVec_sub,mulVec_mulVec,h x y]

/-- Use a trial vector in the exterior square to lower-bound leakage (sec:moving). -/
lemma Opposite.lower (h : Opposite L R) (x : X) (y : Y) (a : ι → ℂ) :
    2*ip (L.U x) (R.outside a y) - ip (L.applied a x) (R.outside a y) ≤
      N₂ (R.outside (L.U x) y) := by
  have z := sq_nonnegative (R.outside (L.U x) y - R.outside (L.applied a x) y)
  have e (b c : ι → ℂ) : ip (R.outside b y) (R.outside c y) = ip b (R.outside c y) := by
    have ht : R.P y *ᵥ R.outside c y = 0 := by
      unfold Family.outside Family.applied
      rw [mulVec_sub,(R.orth y).applied,sub_self]
    change ip (b-R.P y *ᵥ b) _ = _
    rw [ip_sub_l,ip_adj,(R.orth y).star,ht]
    simp [ip]
  have f (b : ι → ℂ) (hb : L.P x *ᵥ b = b) :
      ip b (R.outside (L.applied a x) y) = ip b (R.outside a y) := by
    rw [h.external,(L.orth x).reduce _ _ hb]
  rw [sq_sub,← ip_self (R.outside (L.applied a x) y),e,e,
    f (L.applied a x) ((L.orth x).applied a),f (L.U x) (L.fixed x)] at z
  linarith only [z]

/-- The two covariance errors cost three halves times the same Young bound. One part is absorbed
exactly by the regularizer (sec:moving). -/
lemma Opposite.dual (h : Opposite L R) (w : Coupled p q μ s) (hs : 0 ≤ s)
    (a : ι → ℂ) (ha : L.M *ᵥ a + s • a = p.mean L.U) :
    ip (p.mean L.U) (a-R.M *ᵥ a) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) + 9/4*s*var p L.U := by
  have e := μ.mono fun z => h.lower z.1 z.2 a
  rw [μ.sub,μ.scale] at e
  have hu := w.corr L.U (R.outside a) (by norm_num : (0:ℝ) < 3/2)
  have hp := w.corr (L.applied a) (R.outside a) (by norm_num : (0:ℝ) < 3/2)
  rw [L.mean_applied] at hp
  rw [R.mean_outside,R.var_outside] at hu hp
  have t : ip (p.mean L.U) (a-R.M *ᵥ a) =
      ip (L.M *ᵥ a) (a-R.M *ᵥ a) + s*ip a (a-R.M *ᵥ a) := by
    rw [← ha,ip_add_l,ip_smul_l]
  have ku := (neg_le_abs _).trans (le_div_iff₀' (by norm_num : (0:ℝ) < 2) |>.mpr hu)
  have kp := (le_abs_self _).trans (le_div_iff₀' (by norm_num : (0:ℝ) < 2) |>.mpr hp)
  linarith only [ku,kp,e,t,mul_le_mul_of_nonneg_left (L.variance_resolved hs ha) hs,
    mul_le_mul_of_nonneg_left (R.var_applied_le a) hs]

/-- One of the two terms on the right of eq:ext. -/
theorem Opposite.leakage [DecidableEq ι] (h : Opposite L R)
    (w : Coupled p q μ s) (hs : 0 ≤ s) (a : ι → ℂ)
    (ha : smooth s L.M *ᵥ a = p.mean L.U) :
    ip (p.mean L.U) (a-smooth s R.M *ᵥ a) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) + 9/4*s*var p L.U := by
  rw [smooth_gap _ hs]
  rw [resolve] at ha
  exact h.dual w hs _ ha

#print axioms Opposite.lower
#print axioms Opposite.leakage
end MIPStar.GapFormal.Moving
