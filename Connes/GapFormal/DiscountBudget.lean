import Connes.GapFormal.DiscountTail

/-! Dinur/paper/costbatch.tex. The linear majorant of geometric
cost after removing the first length. The slack is charged once. -/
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
open Fee Real
namespace Bill

/-- Affine majorant of the discounted cost at each length (sec:ramp). -/
def bound (p l : ℝ) (D : ℕ → ℝ) (j : ℕ) :=
  u*p + w*(u+H₀)*D j + z₀*(1+2*((j:ℝ)+Fee.d))*l

variable {p l : ℝ} {D : ℕ → ℝ}

/-- The tail majorant is nonnegative (sec:ramp). -/
lemma bound_pos (hp : 0 ≤ p) (hl : 0 ≤ l) (hd : ∀ j, 0 ≤ D j) (j : ℕ) :
    0 ≤ bound p l D j := by
  have a := u_pos
  have b := w_pos
  have c := g_pos.trans hg
  have d := z_pos
  have f := Fee.d_pos
  have e := hd j
  unfold bound
  positivity

/-- One discounted step preserves the proposed majorant (sec:ramp). -/
lemma recurse (h : ∀ j, 0 ≤ D j) (j : ℕ) :
    w*(u*(p+D j-D (j+1)) + H₀*D j + z₀*(1+2*(j:ℝ))*l) +
      α*bound p l D (j+1) ≤ bound p l D j := by
  have e := mul_le_mul_of_nonneg_right tail_le (mul_nonneg w_pos.le (h (j+1)))
  have f := congrArg (fun x => z₀*l*x) wait
  simp only [bound,Nat.cast_add,Nat.cast_one,w] at e ⊢
  dsimp only at f
  linarith only [e,f]

/-- Apply the geometric comparison at length two (sec:ramp). -/
theorem tail {C Z V : ℕ → ℝ} (M : ℝ) (hp : 0 ≤ p) (hl : 0 ≤ l)
    (h : ∀ j, 0 ≤ D j) (cap : ∀ j, V j ≤ M)
    (g : ∀ j, V j = w*(u*C j + G₀*Z j) + α*V (j+1))
    (a : ∀ j, C j ≤ p+D j-D (j+1))
    (b : ∀ j ≥ 2, Z j ≤ (√(D j)+√((1+2*(j:ℝ))*l))^2) :
    V 2 ≤ bound p l D 2 := by
  refine comparison V _ M (fun j _ => cap j)
    (fun j _ => bound_pos hp hl h j) ?_ 2 le_rfl
  intro j hj
  have r := (mul_le_mul_of_nonneg_left (b j hj) g_pos.le).trans (absorb (h j) (by positivity))
  have e := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (a j) u_pos.le) r) w_pos.le
  linarith only [g j,e,recurse (p:=p) (l:=l) h j]

#print axioms tail
end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
