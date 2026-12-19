import Connes.Phase3Obstruction.FlintCharge

/-! Combine the two controls from SkewGrid, keeping distinct constants
for clean centrality pairs and the three commuting pairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Oriented (Chart all)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {c : F → F → F → ℝ} {t : F → F → ℝ}

theorem angle (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1)
    (m : all c ≤ 323000) (n : all (fun _ => t) ≤ 36000) :
    let r := (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
      12500000*δ^2
    (7546/10000*(metric d).dot (loss x X) (loss x X) + 7310/10000*(metric d).dot (loss y X) (loss y X) ≤ r) ∧
    (8327/10000*(metric d).dot (loss x X) (loss x X) + 6277/10000*(metric d).dot (loss y X) (loss y X) ≤ r) := by
  let f := lift19 a b X
  have e := transfer p hx (g:=49/64) (h:=49/64) (z:=0) (by norm_num) (by norm_num)
    (by
      have k := array_gap (metric d) f
      rw [Form.add',mul_add] at k
      exact k.trans_eq (add_zero _).symm)
  have r := transfer p hx (g:=27/32) (h:=53/80) (z:=0) (by norm_num) (by norm_num)
    ((Steep.grids (metric d) f).trans_eq (add_zero _).symm)
  have h := (metric d).pos (loss x X)
  have j := (metric d).pos (loss y X)
  dsimp only at e r ⊢
  unfold factor at e r
  constructor <;> linarith only [e,r,h,j,sq_nonneg δ,mul_le_mul_of_nonneg_left m (sq_nonneg δ),
    mul_le_mul_of_nonneg_left n (sq_nonneg δ)]

theorem angled (g : Residue.Close δ (2*δ) x y) (hx : matrixOpNorm X ≤ 1) :
    let r := (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
      12500000*δ^2
    (7546/10000*(metric d).dot (loss x X) (loss x X) + 7310/10000*(metric d).dot (loss y X) (loss y X) ≤ r) ∧
    (8327/10000*(metric d).dot (loss x X) (loss x X) + 6277/10000*(metric d).dot (loss y X) (loss y X) ≤ r) := by
  obtain ⟨a,b,p,u,v⟩ := g
  rcases p.rel with h|h
  · exact angle (chart p h u v) hx leftBound rightBound
  · exact angle (flatChart p h u v) hx (acrossMean.trans (by norm_num))
      (alongMean.trans (by norm_num))

theorem planar (p : Clean δ a b) (h : Near δ (ck a b) 1) (u : Near (2*δ) x a)
    (v : Near (2*δ) y b) (hx : matrixOpNorm X ≤ 1) :
    9923/10000*(metric d).dot (loss x X) (loss x X) + 9923/10000*(metric d).dot (loss y X) (loss y X) ≤
      (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        4900000*δ^2 := by
  have m := flatChart p h u v
  have q := flatTransfer m hx
    (grids (metric d) (lift19 a b X)).2
  have z := Skew.off_bound (δ:=δ/13) (h.mono (by linarith)) hx
  unfold Skew.off at z
  dsimp only at q
  linarith only [(metric d).pos (loss x X),(metric d).pos (loss y X),q,z,sq_nonneg δ,
    mul_le_mul_of_nonneg_left acrossMean (sq_nonneg δ),
    mul_le_mul_of_nonneg_left alongMean (sq_nonneg δ)]

theorem symmetric (g : Residue.Close δ (2*δ) x y) (h : Residue.Close δ (2*δ) y x)
    (hx : matrixOpNorm X ≤ 1) :
    7428/10000*(metric d).dot (loss x X) (loss x X) + 7428/10000*(metric d).dot (loss y X) (loss y X) ≤
      (metric d).dot (loss x X + loss y X) (loss x X + loss y X) + 12500000*δ^2 := by
  have a := (angled g hx).1
  have b := (angled h hx).1
  rw [add_comm (loss y X) (loss x X)] at b
  linarith only [a,b]

#print axioms symmetric
#print axioms angled
#print axioms planar
end
end MIPStar.Connes.Phase3Obstruction.Flint
