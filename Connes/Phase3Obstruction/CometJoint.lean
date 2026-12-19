import Connes.Phase3Obstruction.CometMoves

/-!
Keep the four shifts together. Only one exceptional term can
occur on any fixed power, so the three squared exceptional
displacements can be paid separately in the total.
-/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open AltPort Crown Crown.Grid Weighted Heat ConnesSeven Finset
open Variance (Bridges Motion)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {X Z : CMatrix d} {δ q : ℝ} {u : UnitaryMatrix d} {j : Fin 5}

def joint (B : Six d) (X : CMatrix d) :=
  (1/4:ℝ) • ((act B.r⁻¹ X + act B.t⁻¹ X) + (act B.u⁻¹ X + act B.v⁻¹ X))

theorem joint_op (B : Six d) (hx : matrixOpNorm X ≤ 1) : matrixOpNorm (joint B X) ≤ 1 := by
  let f (x : UnitaryMatrix d) := act x⁻¹ X
  rw [joint,← Complex.coe_smul, matrixOpNorm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/4)]
  linarith only [matrixOpNorm_add_le (f B.r + f B.t) (f B.u + f B.v),
    matrixOpNorm_add_le (f B.r) (f B.t),matrixOpNorm_add_le (f B.u) (f B.v),
    act_op B.r⁻¹ X,act_op B.t⁻¹ X,act_op B.u⁻¹ X,act_op B.v⁻¹ X,hx]

theorem translate (B : Six d) (X : CMatrix d) (x : UnitaryMatrix d) :
    4*disp x (joint B X) ≤ disp (ad B.r x) X + disp (ad B.t x) X +
      (disp (ad B.u x) X + disp (ad B.v x) X) := by
  let f (y : UnitaryMatrix d) := act x (act y⁻¹ X)-act y⁻¹ X
  rw [←disp_ad,←disp_ad,←disp_ad,←disp_ad,disp,joint,act_scale,←smul_sub,
    hs_scale,abs_of_pos (by norm_num : (0:ℝ) < 1/4),map_add,map_add,map_add,
    add_sub_add_comm,add_sub_add_comm (act x (act B.r⁻¹ X)),
    add_sub_add_comm (act x (act B.u⁻¹ X))]
  change _ ≤ hsNorm (f B.r)+hsNorm (f B.t)+(hsNorm (f B.u)+hsNorm (f B.v))
  linarith only [hsNorm_add_le (f B.r+f B.t) (f B.u+f B.v),hsNorm_add_le (f B.r) (f B.t),
    hsNorm_add_le (f B.u) (f B.v)]

def exceptional (B : Six d) (X : CMatrix d) (u : UnitaryMatrix d) (j : Fin 5) (n : F) :=
  disp (ad u (B.H j ^ n.val)) X

def term (B : Six d) (X : CMatrix d) (u : UnitaryMatrix d) (j : Fin 5) (i : Fin 5) (n : F) :=
  if i=j then exceptional B X u j n else 0

theorem rest (h : Shift B δ q X u j) (hx : matrixOpNorm X ≤ 1) (i : Fin 5) (n : F) :
    disp (ad u (B.H i ^ n.val)) X ≤
      term B X u j i n + disp (B.H i ^ n.val) X + 180*δ := by
  have p := (h.rest (j+1) (by fin_cases j <;> decide)).pos
  by_cases w : i = j
  · subst i
    rw [term,if_pos rfl,exceptional]
    linarith only [p,disp_pos (B.H j ^ n.val) X]
  rw [term,if_neg w,zero_add,ad_pow]
  linarith only [((h.rest i w).pow n.val).disp hx,mul_le_mul_of_nonneg_right
    (Residue.val_bound n) (show 0 ≤ δ by linarith only [p])]

theorem price {d x y z e : ℝ} (hd : 0 ≤ d) (h : 4*d ≤ e + (3*x+y+z)) :
    16*d^2 ≤ 6/5*e^2 + 30*(3*x^2 + y^2 + z^2) := by
  linarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd) h 2,
    sq_nonneg (e-5*(3*x+y+z)),sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

theorem entry (g : Moves B δ) (t : Shift B δ q X B.t 3) (u : Shift B δ q X B.u 4)
    (v : Shift B δ q X B.v 2) (hx : matrixOpNorm X ≤ 1) (i : Fin 5) (n : F) :
    16*disp (B.H i ^ n.val) (joint B X)^2 ≤
      6/5*((term B X B.t 3 i n)^2 + (term B X B.u 4 i n)^2 + (term B X B.v 2 i n)^2) +
      30*(3*disp (B.H i ^ n.val) X^2 + disp (B.H (turn i) ^ n.val) X^2 + (612*δ)^2) := by
  have e : (term B X B.t 3 i n + term B X B.u 4 i n + term B X B.v 2 i n)^2 =
      (term B X B.t 3 i n)^2 + (term B X B.u 4 i n)^2 + (term B X B.v 2 i n)^2 := by
    fin_cases i <;> simp +decide [term]
  have a : disp (ad B.r (B.H i ^ n.val)) X ≤ disp (B.H (turn i) ^ n.val) X + 72*δ := by
    rw [ad_pow]
    linarith only [((g.permutes i).pow n.val).disp hx,
      mul_le_mul_of_nonneg_right (Residue.val_bound n) g.cycle.pos]
  rw [←e]
  apply price (disp_pos _ _)
  linarith only [a,translate B X (B.H i ^ n.val),rest t hx i n,rest u hx i n,rest v hx i n]

#print axioms entry
end
end MIPStar.Connes.Phase3Obstruction.Comet
