import Connes.GapFormal.WideData

/-! costrank.tex. Rearrangement, average head difference and Jensen inequalities. -/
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
/-- The top rank gives the observation probability of the chosen point mode (sec:directions). -/
lemma point_head (x : V F) :
    U ρ x (one (Alphabet F)) = (Dirs).E (fun s => (nearby ρ x s).w (mode ρ x)) := by
  rw [U,padded_top]
  rfl

/-- Average the leading point rank by line agreement with the modes (sec:directions). -/
lemma agree_mean : meanV (Pts) (U ρ) (one (Alphabet F)) =
    (Lns).E (fun w => home (Par) readAt (mode ρ ∘ run w) (ρ w)) := by
  have k := incident (fun x w t => (localLaw ρ w t).w (mode ρ x))
  simp only [meanV,point_head]
  exact k

/-- Express the difference of leading means by gap and centered agreement (sec:directions). -/
lemma head_diff : 2*(Z ρ (one (Alphabet F))-meanV (Pts) (U ρ) (one (Alphabet F))) =
    spread (Z ρ)-(Lns).E (ws ρ) := by
  rw [agree_mean]
  unfold ws signedHit
  rw [Draw.add,Draw.sub,Draw.const,Draw.scale]
  change _ = _ - (_+(Lns).E fun w => rest (R ρ w))
  rw [← rest_mean]
  change _ = _ - (_+rest (Z ρ))
  unfold rest spread
  ring

/-- Padding commutes with the raw conditional mean (sec:directions). -/
lemma padded_mean (x : V F) : left (Answer F) (pointLaw ρ x).w =
    meanV (Dirs) (fun s => left (Answer F) (nearby ρ x s).w) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr _ => exact ((Dirs).const 0).symm

/-- Compare the sorted point law with the conditional rank vectors (sec:directions). -/
lemma point_major (x : V F) (z : Rank (Alphabet F) → ℝ) (h : Antitone z) :
    Grove.Decode.inner (U ρ x) z ≤
    (Dirs).E fun s => Grove.Decode.inner (P ρ (through x s) s.2) z := by
  rw [U,padded_mean]
  exact major (Dirs) _ z h

/-- Test the sorted comparison with the point ranks themselves (sec:directions). -/
lemma point_joint (x : V F) :
    mass (U ρ x) ≤
    (Dirs).E fun s => Grove.Decode.inner (U ρ x) (P ρ (through x s) s.2) := by
  have k := (Dirs).mono fun s => down_inner (left (Answer F) (pointLaw ρ x).w)
    (left (Answer F) (nearby ρ x s).w)
  simp only [left_inner] at k
  rw [inner_avg] at k
  change Grove.Decode.inner (pointLaw ρ x).w (pointLaw ρ x).w ≤ _ at k
  rw [inner_self] at k
  rw [U_mass]
  exact k

/-- The joint pairing covers the mean squared point mass (sec:directions). -/
lemma joint_ge : (Pts).E (fun x => mass (U ρ x)) ≤ jointMean (U ρ) (P ρ) := by
  have k := incident fun x w t => Grove.Decode.inner (U ρ x) (P ρ w t)
  exact ((Pts).mono (point_joint ρ)).trans k.le

/-- Average the rearrangement comparison over all raw points (sec:directions). -/
lemma global_major (z : Rank (Alphabet F) → ℝ) (h : Antitone z) :
    Grove.Decode.inner (meanV (Pts) (U ρ)) z ≤ Grove.Decode.inner (Z ρ) z := by
  have k := (Pts).mono fun x => point_major ρ x z h
  rw [avg_inner,rotate (fun w t => Grove.Decode.inner (P ρ w t) z)] at k
  simp only [avg_inner] at k
  exact k

/-- Keep the leading rank correction in the mean pairing (sec:directions). -/
lemma rank_cap :
    Grove.Decode.inner (meanV (Pts) (U ρ)) (Z ρ) ≤ mass (Z ρ) -
      spread (Z ρ)*(spread (Z ρ)-(Lns).E (ws ρ))/2 := by
  rw [← head_diff]
  have k := flat_bound _ _ (global_major ρ _ (flat_desc _ (z_shape ρ)))
  linarith only [k]

/-- Retain the first two profile variances in the second moment bound (sec:directions). -/
lemma rank_jensen :
    2*secondMoment (P ρ) ≥ 2*mass (Z ρ) +
    ((Lns).E (fun w => (bs ρ w)^2) - (spread (Z ρ))^2) +
    ((Lns).E (fun w => (ls ρ w)^2) - (rest (Z ρ))^2) :=
  (moment_pair (Lns) (R ρ)).trans
    (mul_le_mul_of_nonneg_left (group_mass (P ρ)) (by norm_num))


#print axioms joint_ge
#print axioms rank_cap
#print axioms rank_jensen
end MIPStar.GapFormal.ScalePrice.Wide
