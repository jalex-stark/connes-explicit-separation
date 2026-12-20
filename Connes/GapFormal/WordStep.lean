import Connes.GapFormal.WordMatch

/-! Dinur/paper/costenergy.tex eq:wordtransfer. The two norm
terms depend on a single iterate of the local channel each. -/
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

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

variable (U V : ι × κ → ℂ) (T : Scan F ι) (H : Scan F κ)
local notation "aP" => (primary T)
local notation "bP" => (primary H)

variable (j : ℕ) (X : Op ι) (Y : Op κ)

/-- View the iterated mean channel as a real linear map (eq:wordtransfer). -/
def repLin : Op ι →ₗ[ℝ] Op ι where
  toFun := repeatL T j
  map_add' := rep_add T j
  map_smul' := by
    intro c x
    change repeatL T j (c • x) = c • repeatL T j x
    induction j with
    | zero => rfl
    | succ j ih => rw [next,next,ih,L_scale]

/-- Expand the iterated Gram operator by appending one measurement (eq:wordtransfer). -/
theorem rep_conj :
    repeatL H (j+1) (Yᴴ*Y) =
    mix (Pts).w (fun z => ∑ a,
      repeatL H j ((Y*bP z a)ᴴ*(Y*bP z a))) := by
  rw [prev]
  change repLin H j (L H (Yᴴ*Y)) = mix _ (fun z => ∑ a,
    repLin H j ((Y*bP z a)ᴴ*(Y*bP z a)))
  simp only [L,mix,map_sum,map_smul,conjTranspose_mul,primary,mean_star,Matrix.mul_assoc]

/-- Open the next left iterate on a vector (eq:wordtransfer). -/
theorem step_left :
    pair v (repeatL T (j+1) X) 1 =
    (Pts).E (fun z => ∑ a, pair ((AL).op (aP z a) *ᵥ v) (repeatL T j X) 1) := by
  rw [next]
  simp only [primary,left_factor v _ _ (mean_star T _ _),L,pair_mix_l,pair_sum_l,Draw.E]

omit [DecidableEq ι] in
/-- Open the next right iterate with its accumulated factor (eq:wordtransfer). -/
theorem step_right :
    pair v X (repeatL H (j+1) (Yᴴ*Y)) =
    (Pts).E (fun z => ∑ a, pair v X
      (repeatL H j ((Y*bP z a)ᴴ*(Y*bP z a)))) := by
  rw [rep_conj]
  simp only [pair_mix_r,pair_sum_r,Draw.E]

#print axioms step_left
#print axioms step_right
end Grove
end MIPStar.GapFormal.ScalePrice
