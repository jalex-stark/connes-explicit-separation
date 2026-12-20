import Connes.GapFormal.ResidualPrice
import Connes.GapFormal.RightEnergy

/-! Dinur/paper/costrest.tex, costenergy.tex eq:resenergy. The
directional variance pays for using a common right action at a point. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- Energy of the mean pinching on the real space of Hermitian matrices (eq:resenergy). -/
def energy (X : Op ι) := tr (X*X) - tr (X*D S X)

variable {Y : Matrix κ ι ℂ} (p : Polar Y)

omit [DecidableEq κ] in
/-- Rewrite the squared norm of a matrix action as a trace (eq:resenergy). -/
lemma effect_square (Y : Matrix κ ι ℂ) {U : Op ι} (h : Uᴴ = U) :
    sqF (Y*U) = tr (U*1*U*(Yᴴ*Y)) := by
  rw [sqF,dot,conjTranspose_mul,h,Matrix.mul_one,← Matrix.mul_assoc,cycle]
  simp only [Matrix.mul_assoc]

omit [DecidableEq κ] in
/-- Use the common opposite action and pay for the directional variance (eq:resenergy). -/
lemma common_energy (V : Point F → F → Op κ) (h : ∀ z a, (V z a)ᴴ = V z a) :
    energy S p.X ≤ tr (C₁*(Yᴴ*Y)) +
      (Pts).E (fun z => ∑ a, sqF (Y*(S.M z).E a - V z a*Y)) := by
  have d : tr (p.X*L S p.X) ≤ tr (p.X*D S p.X) :=
    bound_right (compare_channels S _ p.pos) p.pos
  have g : tr (L S 1*(Yᴴ*Y)) - tr (p.X*L S p.X) ≤
      (Pts).E (fun z => ∑ a, sqF (Y*(S.M z).E a - V z a*Y)) := by
    simp only [L,← m_right,← m_left,mixed_trace,Matrix.sum_mul,Matrix.mul_sum,
      tr_sum,← Draw.sub,← sum_sub_distrib]
    refine Draw.mono _ fun z => sum_le_sum fun a _ => ?_
    have q := p.right_energy (mean_star S z a) (h z a)
    rw [effect_square Y (mean_star S z a)] at q
    simpa only [Matrix.mul_assoc] using q
  rw [L_one,Matrix.sub_mul,Matrix.one_mul,tr_sub] at g
  rw [energy,p.gram]
  linarith only [g,d]

#print axioms common_energy
end Grove
end MIPStar.GapFormal.ScalePrice
