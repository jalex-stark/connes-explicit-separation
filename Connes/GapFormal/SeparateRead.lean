import Connes.GapFormal.DualTest
import Connes.GapFormal.StackRead
import Connes.GapFormal.SeparatePrice

/-! Dinur/paper/costdirect.tex eq:separate. A comparison of any
summaries imposed on an accepting answer pair is covered by the
actual loss and the common information cost. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X Y A B ι κ J L : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype L] [DecidableEq L] {G : Game X Y A B} {price : J → Penalty}
  (S : Exposure G price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)
namespace Stack

/-- A matching pair of full readouts on two different vectors (eq:separate). -/
def dual := dist (readL (S.P x) f) (readR (S.Q y) g) (S.u x) (S.v y)

/-- Split the dual comparison into the agreeing-vector difference and two rejection energies
(eq:separate). -/
theorem dual_blocks :
    let J := losing (S.P x) (S.Q y) (fun a b => decide (f a ≠ g b))
    dual S x y f g = N₂ ((1-J) *ᵥ (S.u x-S.v y)) +
      N₂ (J *ᵥ S.u x) + N₂ (J *ᵥ S.v y) := by
  have e := read_miss (S.P x) (S.Q y) f g
  have hp : paired (readL (S.P x) f) (readR (S.Q y) g) =
      1-losing (S.P x) (S.Q y) (fun a b => decide (f a ≠ g b)) := by
    rw [← e,miss,full,sub_sub_cancel]
  rw [dual,(reads _ _ _ _).blocks,hp,e]

variable {a T : ℝ}

/-- Both displacements are priced together, including the matching block (eq:separate). -/
theorem separate (h : ∀ u v, G.V x y u v = true → f u = g v)
    (ha : Support a T) (ht : Funds price 1 (1/(a*T-1)) T)
    (hs : separationPrice ∈ Set.range price) :
    dual S x y f g / 2 ≤ a*T*Signal.loss S x y + max (628/1000) (T/2)*S.D x y := by
  let P := S.P x
  let Q := S.Q y
  let R := P.cut ⊗ₖ (1 : Op κ)
  let K := (1 : Op ι) ⊗ₖ Q.cut
  let j := fun u v => decide (f u ≠ g v)
  have hp : Orth R := Orth.tensor ⟨P.hermitian,P.twice⟩ Orth.identity
  have hq : Orth K := Orth.tensor Orth.identity ⟨Q.hermitian,Q.twice⟩
  have rk : R*K = S.both x y := by
    simp only [R,K,P,Q,Exposure.both,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have kr : K*R = S.both x y := by
    simp only [R,K,P,Q,Exposure.both,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have hz : (R*K) *ᵥ S.z x y = S.z x y := by rw [rk]; exact S.fix_z ..
  have e := separate_blocks hp hq (rk.trans kr.symm) (losing_orth P Q j)
    (left_cut_comm P Q j) (right_cut_comm P Q j) hz (S.fix_u x) (S.fix_v y) ha.positive
  rw [rk,Support.inverse] at e
  have h₁ : N₂ (losing P Q j *ᵥ S.z x y) ≤ Signal.loss S x y :=
    restrict_event (good:=G.V x y) P Q j (fun u v hv => by simp [j,h u v hv]) _
  have h₂ := Support.covers ht hs (add_nonneg (sq_nonnegative _) (sq_nonnegative _))
    (S.cost x y)
  rw [dual_blocks]
  unfold j P Q at e h₁
  unfold Exposure.both at e
  linarith only [e,h₂,mul_le_mul_of_nonneg_left h₁ (zero_lt_one.trans ha.pos).le]

end Stack
#print axioms Stack.dual_blocks
#print axioms Stack.separate
end MIPStar.GapFormal.ScalePrice
