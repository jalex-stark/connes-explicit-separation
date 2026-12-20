import Connes.GapFormal.WideVector

/-! costrank.tex. Concrete variables for 153 coordinates and 460 letters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

variable (ρ : Reports F)


/-- Common padded alphabet for raw scalars and polynomial reports (sec:directions). -/
abbrev Alphabet (F : Type) := F ⊕ Answer F


/-- Distinct raw polynomials have the required small collision probability (sec:directions). -/
lemma small_collision (q : Fintype.card F = 2^18) :
    HS.Collision (Par) readAt Grove.Raw.err := by
  have k := Wire.collision (F:=F) 459
  rw [q,show ((↑(2^18:ℕ)):ℝ) = 262144 by norm_num] at k
  exact fun a b e => (k a b e).trans (by norm_num [Grove.Raw.err])

/-- Most probable scalar of the raw point law (sec:directions). -/
def mode (x : V F) := champion (pointLaw ρ x).w
/-- Sorted padded raw point distribution (sec:directions). -/
def U (x : V F) := down (left (Answer F) (pointLaw ρ x).w)
/-- Sorted padded observation of a raw line report (sec:directions). -/
def P (w : Lines F) := Grove.Decode.profile readAt (ρ w)
/-- Overall mean profile of the observed reports (sec:directions). -/
def Z := overall (P ρ)
/-- Excess collision mass from evaluating one line report (sec:directions). -/
def D (w : Lines F) := delta (Par) readAt (ρ w)
/-- Mean rank profile for one raw line (sec:directions). -/
def R (w : Lines F) := groupMean (P ρ) w
/-- Difference of the two leading ranks (sec:directions). -/
def bs (w : Lines F) := spread (R ρ w)
/-- Probability mass outside the two leading ranks (sec:directions). -/
def ls (w : Lines F) := rest (R ρ w)
/-- Centered agreement with the point modes including the rest term (sec:directions). -/
def ws (w : Lines F) := signedHit (Par) readAt (mode ρ ∘ run w) (ρ w)
/-- Centered best agreement with the modes on a raw line (sec:directions). -/
def ss (w : Lines F) := affinity (Par) readAt (mode ρ ∘ run w)

/-- The line rank profile is a decreasing probability vector (sec:directions). -/
lemma r_shape (w : Lines F) : Shape (R ρ w) := row_shape (Par) readAt (ρ w)

/-- The mean profile is a decreasing probability vector (sec:directions). -/
lemma z_shape : Shape (Z ρ) := shape_mean (Lns) (r_shape ρ)

/-- The collision excess is nonnegative (sec:directions). -/
lemma d_pos (w : Lines F) : 0 ≤ D ρ w :=
  (Par).nn fun t => excess_pos (ρ w) (readAt t)

/-- Exchange a point-conditioned sample for a uniform raw line and parameter (sec:directions). -/
lemma rotate (g : Lines F → F → ℝ) :
    (Pts).E (fun x => (Dirs).E (fun d => g (through x d) d.2)) =
      (Lns).E (fun w => (Par).E fun t => g w t) :=
  incident (fun _ w t => g w t)
/-- Sorting the observed report law preserves squared mass (sec:directions). -/
lemma P_mass (w : Lines F) (t : F) : mass (P ρ w t) = mass (localLaw ρ w t).w := by
  unfold P Grove.Decode.profile
  rw [down_mass,left_mass]
  rfl

/-- Sorting the point law preserves squared mass (sec:directions). -/
lemma U_mass (x : V F) : mass (U ρ x) = mass (pointLaw ρ x).w := by
  rw [U,down_mass,left_mass]

/-- Raw loss is one minus the observation second moment (sec:directions). -/
lemma raw_moment : rawLoss ρ = 1-secondMoment (P ρ) := by
  have k := rotate fun w t => mass (localLaw ρ w t).w
  simp only [rawLoss,secondMoment,P_mass]
  exact congrArg (fun z => 1-z) k

/-- Raw loss is nonnegative (sec:directions). -/
lemma raw_nn : 0 ≤ rawLoss ρ := by
  apply sub_nonneg.mpr
  refine le_trans ((Pts).mono ?_) ((Pts).const 1).le
  intro x
  exact ((Dirs).mono (fun s => mass_cap (nearby ρ x s))).trans ((Dirs).const 1).le

/-- The directional change is nonnegative (sec:directions). -/
lemma change_nn : 0 ≤ change ρ := (Pts).nn fun _ => (Dirs).nn fun _ => Grove.Decode.dist_pos _ _

/-- Express the charged loss by point and report moments (sec:directions). -/
lemma tariff_moment :
    tariff ρ = 1-secondMoment (P ρ) +
      gamma*(secondMoment (P ρ) - (Pts).E (fun x => mass (U ρ x))) := by
  have k := loss_eq ρ
  rw [loss,raw_moment] at k
  simp only [tariff,raw_moment,U_mass,gamma]
  linarith only [k]

/-- Express the collision excess using the difference of squared masses (sec:directions). -/
lemma D_eq (w : Lines F) :
    D ρ w = (Par).E (fun t => mass (P ρ w t))-mass (ρ w).w := by
  unfold D delta extra
  rw [Draw.sub,Draw.const]
  simp only [P_mass]
  rfl


#print axioms small_collision
#print axioms tariff_moment
#print axioms D_eq
end MIPStar.GapFormal.ScalePrice.Wide
