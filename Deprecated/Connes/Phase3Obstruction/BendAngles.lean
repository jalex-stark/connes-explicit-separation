import Deprecated.Connes.Phase3Obstruction.BendCharge

/-! Combine the two controls from SkewGrid, keeping distinct constants
for clean centrality pairs and the three commuting pairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Bend
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Oriented (Chart all chart costs commuting flatCosts bothSq pairPrice pairMeanEq)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {c : F → F → F → ℝ} {t : F → F → ℝ}

theorem angle (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1)
    (m : all c ≤ 601000) (n : all (fun _ => t) ≤ 76000) :
    let r := (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
      50100000*δ^2
    (7525/10000*(metric d).dot (loss x X) (loss x X) + 7525/10000*(metric d).dot (loss y X) (loss y X) ≤ r) ∧
    (8306/10000*(metric d).dot (loss x X) (loss x X) + 64943/100000*(metric d).dot (loss y X) (loss y X) ≤ r) := by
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
  constructor <;> linarith only [e,r,h,j,sq_nonneg δ,mul_le_mul_of_nonneg_left m (sq_nonneg δ),
    mul_le_mul_of_nonneg_left n (sq_nonneg δ)]

theorem angled (g : Residue.Close δ (2*δ) x y) (hx : matrixOpNorm X ≤ 1) :
    let r := (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
      50100000*δ^2
    (7525/10000*(metric d).dot (loss x X) (loss x X) + 7525/10000*(metric d).dot (loss y X) (loss y X) ≤ r) ∧
    (8306/10000*(metric d).dot (loss x X) (loss x X) + 64943/100000*(metric d).dot (loss y X) (loss y X) ≤ r) := by
  obtain ⟨a,b,p,u,v⟩ := g
  rcases p.rel with h|h
  · exact angle (chart p h u v) hx costs.1 costs.2
  · exact angle (commuting p h u v) hx (flatCosts.1.trans (by norm_num))
      (flatCosts.2.trans (by norm_num))

theorem planar (p : Clean δ a b) (h : Near δ (ck a b) 1) (u : Near (2*δ) x a)
    (v : Near (2*δ) y b) (hx : matrixOpNorm X ≤ 1) :
    97049/100000*(metric d).dot (loss x X) (loss x X) + 97049/100000*(metric d).dot (loss y X) (loss y X) ≤
      (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        20900000*δ^2 := by
  have m := commuting p h u v
  have q := transfer m hx (g:=63/64) (h:=63/64) (by norm_num) (by norm_num)
    (Skew.grids (metric d) (lift19 a b X)).2
  have z := Skew.off_bound (δ:=δ/13) (h.mono (by linarith)) hx
  unfold Skew.off at z
  dsimp only at q
  linarith only [(metric d).pos (loss x X),(metric d).pos (loss y X),q,z,sq_nonneg δ,
    mul_le_mul_of_nonneg_left flatCosts.1 (sq_nonneg δ),
    mul_le_mul_of_nonneg_left flatCosts.2 (sq_nonneg δ)]

#print axioms angled
#print axioms planar
end
end MIPStar.Connes.Phase3Obstruction.Bend
