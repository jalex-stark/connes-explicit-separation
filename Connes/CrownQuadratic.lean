module

public import Connes.CrownAverage

@[expose] public section
/-! FINITE2 (4). From a grid inequality to a quadratic inequality for
contractions. All tolerances on displacements here are unsquared. -/
namespace MIPStar.Connes.Crown

open Grid ThomGame.Analysis
noncomputable section

variable {d : ℕ} [NeZero d] {x y : UnitaryMatrix d} {δ : ℝ}

omit [NeZero d] in
theorem avg3_le {f g : Array19 (CMatrix d)} {w : ℝ}
    (h : ∀ i j k, (metric d).dot (f i j k) (g i j k) ≤ w) :
    (dot3 (metric d)).dot f g ≤ w :=
  avg_le fun i => avg_le fun j => avg_le fun k => h i j k

omit [NeZero d] in
theorem le_avg3 {f g : Array19 (CMatrix d)} {w : ℝ}
    (h : ∀ i j k, w ≤ (metric d).dot (f i j k) (g i j k)) :
    w ≤ (dot3 (metric d)).dot f g := by
  have u := avg_mono (fun i => avg_mono (fun j => avg_mono (fun k => h i j k)))
  simp only [avg_const] at u
  exact u

private theorem pointwise {A B : CMatrix d} {e : ℝ}
    (n : hsNorm A ≤ 4) (err : hsNorm (A-B) ≤ e) (s : e ≤ 1) :
    (metric d).dot A A - 9*e ≤ (metric d).dot B B ∧
    (metric d).dot B B ≤ (metric d).dot A A + 9*e := by
  have a := triangle A B 0
  have b := triangle B A 0
  rw [sub_zero, sub_zero] at a
  rw [sub_zero, sub_zero, hsNorm_sub_comm B A] at b
  have t : hsNorm A + hsNorm B ≤ 9 := by linarith
  rw [metric_self, metric_self]
  have q := add_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B)
  have hp := (hsNorm_nonneg _).trans err
  have h1 := mul_le_mul_of_nonneg_right
    (show hsNorm A - hsNorm B ≤ e by linarith) q
  have h2 := mul_le_mul_of_nonneg_right
    (show hsNorm B - hsNorm A ≤ e by linarith) q
  have ht := mul_le_mul_of_nonneg_left t hp
  constructor <;> linarith only [h1,h2,ht]

/-- Uniform perturbation of the two quadratic forms under an isometric lift. -/
theorem transfer (x y : UnitaryMatrix d) {X Y : CMatrix d} {R : Array19 (CMatrix d)}
    {e : ℝ} (n : hsNorm X ≤ 1) (t : hsNorm Y ≤ 4) (s : e ≤ 1)
    (err : ∀ i j k, hsNorm (lift19 x y Y i j k - R i j k) ≤ e) :
    let f := lift19 x y X
    let b := metric d
    let c := dot3 b
    b.dot X Y - e ≤ c.dot f R ∧ c.dot f R ≤ b.dot X Y + e ∧
    b.dot Y Y - 9*e ≤ c.dot R R ∧ c.dot R R ≤ b.dot Y Y + 9*e := by
  have bound (i j k : F) :
      (metric d).dot X Y - e ≤ (metric d).dot (lift19 x y X i j k) (R i j k) ∧
      (metric d).dot (lift19 x y X i j k) (R i j k) ≤ (metric d).dot X Y + e := by
    have m : hsNorm (lift19 x y X i j k) ≤ 1 := (act_norm _ _).le.trans n
    have he (Z : CMatrix d) (p : hsNorm Z ≤ e) :
        (metric d).dot (lift19 x y X i j k) Z ≤ e :=
      (dot_cs _ _).trans ((mul_le_mul m p (hsNorm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have u := he _ (err i j k)
    have v := he (R i j k - lift19 x y Y i j k)
      (by rw [hsNorm_sub_comm]; exact err i j k)
    rw [(metric d).sub', lift19, lift19, act_dot] at u v
    unfold lift19
    constructor <;> linarith only [u,v]
  have sqs (i j k : F) := pointwise ((act_norm _ Y).le.trans t) (err i j k) s
  simp only [lift19, act_dot] at sqs
  exact ⟨le_avg3 fun i j k => (bound i j k).1,
    avg3_le fun i j k => (bound i j k).2, le_avg3 fun i j k => (sqs i j k).1,
    avg3_le fun i j k => (sqs i j k).2⟩

namespace Grid.Local

variable (p : Local δ x y)
include p

/-- Local approximate polynomial gap for each of the ten pairs. -/
theorem quadratic {X : CMatrix d} (h : matrixOpNorm X ≤ 1) (s : 81920*δ ≤ 1) :
    let b := metric d
    let L := loss x X + loss y X
    49/64*b.dot X L ≤ b.dot L L + 819200*δ := by
  have a := (hsNorm_le_matrixOpNorm X).trans h
  have m := loss_norm x a
  have n := loss_norm y a
  have w : hsNorm (loss x X + loss y X) ≤ 4 := by linarith [hsNorm_add_le (loss x X) (loss y X)]
  have j := transfer x y a w s (p.both h)
  have u := array_gap (metric d) (lift19 x y X)
  dsimp only at j ⊢
  linarith only [j.1,j.2.2.2,u,p.ox.pos]

/-- The single-summand squared norm to subtract when adding pair inequalities. -/
theorem diagonal {X : CMatrix d} (h : matrixOpNorm X ≤ 1) (s : 81920*δ ≤ 1) :
    (metric d).dot (loss x X) (loss x X) ≤ (metric d).dot X (loss x X) + 409600*δ := by
  have a := (hsNorm_le_matrixOpNorm X).trans h
  have n : hsNorm (loss x X) ≤ 4 := (loss_norm x a).trans (by norm_num)
  have j := transfer x y a n (show 40960*δ ≤ 1 by linarith) (p.residual_x h)
  have u := (P_proj (metric d)).residual (lift19 x y X)
  dsimp only at j
  linarith only [j.2.1,j.2.2.1,u]

end Grid.Local

#print axioms Grid.Local.quadratic
#print axioms Grid.Local.diagonal

end
end MIPStar.Connes.Crown
