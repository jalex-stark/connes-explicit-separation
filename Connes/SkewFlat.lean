module

public import Connes.SkewPair

@[expose] public section
/-! SKEW §4. The last three lamps commute approximately. Their
central-coordinate variation is small in the auxiliary chart. -/
namespace MIPStar.Connes.Skew
open Crown Grid ThomGame.Analysis ConnesSeven Residue
variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}

theorem mean_delta (f : F → F → CMatrix d) (k : F) {r : ℝ}
    (h : ∀ z p, hsNorm (f p k - f p z) ≤ r) :
    hsNorm (avg (fun p => f p k) - avg (fun z => avg (fun p => f p z))) ≤ r := by
  have a := hs_avg_sub (f:=fun _ : F => avg (fun p => f p k))
    (g:=fun z => avg (fun p => f p z)) (fun z => hs_avg_sub (h z))
  rw [avg_const] at a
  exact a

theorem central (g : Near (13*δ) (ck a b) 1) (hx : matrixOpNorm X ≤ 1) (i j k : F) :
    hsNorm (off a b X i j k) ≤ 936*δ := by
  have hd : 0 ≤ δ := by linarith only [g.pos]
  have h (p q : F) : Near (234*δ) (section19 a b i p q) (a^i.val*b^p.val) := by
    have r := (g.pow q.val).left (a^i.val*b^p.val)
    rw [one_pow,mul_one] at r
    exact r.mono (by linarith only [mul_le_mul_of_nonneg_right (val_bound q) hd])
  have w (z p : F) : hsNorm (lift19 a b X i p k - lift19 a b X i p z) ≤ 936*δ :=
    (((h p k).trans (h p z).symm).action hx).trans_eq (by ring)
  exact mean_delta (lift19 a b X i) k w

theorem off_bound (g : Near (13*δ) (ck a b) 1) (hx : matrixOpNorm X ≤ 1) :
    (dot3 (metric d)).dot (off a b X) (off a b X) ≤ (936*δ)^2 := by
  apply avg_le
  intro i
  apply avg_le
  intro j
  apply avg_le
  intro k
  rw [metric_self]
  exact pow_le_pow_left₀ (hsNorm_nonneg _) (central g hx i j k) 2

theorem angled (g : Residue.Close δ (2*δ) x y) (hx : matrixOpNorm X ≤ 1) :
    5/6*(metric d).dot X (loss x X) + 2/3*(metric d).dot X (loss y X) ≤
      (33/32)^2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        520000000*δ^2 := by
  obtain ⟨a,b,p,u,v⟩ := g
  exact (pair (chart p u v hx)).1.trans (by linarith only [sq_nonneg δ])

theorem planar (g : Residue.Close δ (2*δ) x y) (hx : matrixOpNorm X ≤ 1)
    (h : Near (5*δ) (ck x y) 1) :
    63/64*(metric d).dot X (loss x X) + 63/64*(metric d).dot X (loss y X) ≤
      (33/32)^2 * (metric d).dot (loss x X + loss y X) (loss x X + loss y X) +
        520000000*δ^2 := by
  obtain ⟨a,b,p,u,v⟩ := g
  have s : Near (13*δ) (ck a b) 1 := ((u.comm v).symm.trans h).mono (by linarith)
  exact (pair (chart p u v hx)).2.trans (by
    linarith only [off_bound s hx,sq_nonneg δ])

#print axioms angled
#print axioms planar
end MIPStar.Connes.Skew
