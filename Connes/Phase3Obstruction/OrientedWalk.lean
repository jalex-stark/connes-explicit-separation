import Connes.Phase3Obstruction.OrientationCost

/-!
Compare each section directly against its two positive shifts.
The inverse shifts follow by changing the section point.
Commuting representatives satisfy a separate estimate by dropping
the central factor on both sides.
-/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Skew (account)
noncomputable section
set_option maxHeartbeats 330000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}

def Chart (a b x y : UnitaryMatrix d) (δ : ℝ) (c : F → F → F → ℝ) (t : F → F → ℝ) :=
  ∀ i j k n : F,
    Near (c j k n * δ/2) (section19 a b i j k*x^n.val)
        (section19 a b (i+n) j (k-n*j)) ∧
    Near (t k n * δ/2) (section19 a b i j k*y^n.val)
        (section19 a b i (j+n) k)

theorem raw (p : Clean δ a b) (h : Pair δ a b) (n i j k : F) :
    Near ((rate j*arc n + 1 + signDiff n j k)*δ) (section19 a b i j k*a^n.val)
        (section19 a b (i+n) j (k-n*j)) ∧
    Near ((19*arc n + 1)*δ) (section19 a b i j k*b^n.val)
        (section19 a b i (j+n) k) := by
  by_cases hn : n.val ≤ 9
  · have u := walk p h n.val i j k
    rw [ZMod.natCast_zmod_val] at u
    rw [arc,min_eq_left (by omega),signDiff,if_pos hn]
    exact ⟨u.1.mono (by linarith only [p.ox.pos]),u.2.mono (by linarith only [p.ox.pos])⟩
  have l := (walk p h (-n).val (i+n) j (k-n*j)).1.symm.right (a^(-n).val)⁻¹
  have r := (walk p h (-n).val i (j+n) k).2.symm.right (b^(-n).val)⁻¹
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, neg_mul, sub_neg_eq_add, sub_add_cancel,
    mul_inv_cancel_right] at l
  rw [ZMod.natCast_zmod_val,add_neg_cancel_right, mul_inv_cancel_right] at r
  have neg : (-n).val = 19-n.val := by
    rw [ZMod.neg_val,if_neg (by intro z; subst n; norm_num at hn)]
  rw [arc,min_eq_right (by omega),← neg,signDiff,if_neg hn]
  exact ⟨(((complement p.ox n).left _).trans l).mono (le_of_eq (by ring)),
    (((complement p.oy n).left _).trans r).mono (le_of_eq (by ring))⟩

theorem chart (p : Clean δ a b) (h : Pair δ a b) (u : Near (2*δ) x a) (v : Near (2*δ) y b) :
    Chart a b x y δ oneX (oneY 0) := by
  intro i j k n
  have m := raw p h n i j k
  have w := mul_le_mul_of_nonneg_right (val_bound n) p.ox.pos
  unfold oneX oneY
  exact ⟨(((u.pow n.val).left _).trans m.1).mono (by linarith only [w]),
    (((v.pow n.val).left _).trans m.2).mono (by linarith only [w])⟩

def flatX (_ _ n : F) := 2*(18*(n.val:ℝ) + 73)
def flatY (_ _ : F) := (146:ℝ)

theorem flatCosts : all flatX ≤ 260000 ∧ all (fun _ => flatY) ≤ 22000 := by
  have a : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
  have b : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
  have e (j k n : F) : flatX j k n^2 =
      1296*(n.val:ℝ)^2 + 10512*n.val + 21316 := by unfold flatX;ring
  constructor
  · apply avg_le
    intro j
    apply avg_le
    intro k
    simp only [Crown.Grid.avg_eq,e,sum_add_distrib,←mul_sum,a,b,
      sum_const,card_univ,show Fintype.card F=19 by decide,nsmul_eq_mul]
    norm_num
  · simp only [all,flatY,avg_const]
    norm_num

theorem commuting (p : Clean δ a b) (h : Near δ (ck a b) 1) (u : Near (2*δ) x a)
    (v : Near (2*δ) y b) : Chart a b x y δ flatX flatY := by
  intro i j k n
  have s (i j k : F) : Near (18*δ) (section19 a b i j k) (a^i.val*b^j.val) := by
    have t := (h.pow k.val).left (a^i.val*b^j.val)
    rw [one_pow,mul_one] at t
    exact t.mono (mul_le_mul_of_nonneg_right (val_bound k) h.pos)
  have t := (Near.swap h).pass j.val
  have k' : Near (18*δ) (ck a (b^j.val)) 1 :=
    Near.ck_one.mpr (t.symm.mono (mul_le_mul_of_nonneg_right (val_bound j) h.pos))
  have m := (k'.pass n.val).symm.left (a^i.val)
  rw [←mul_assoc (a^i.val) (b^j.val),←mul_assoc (a^i.val) (a^n.val)] at m
  have w := mul_le_mul_of_nonneg_right (val_bound n) h.pos
  constructor
  · have e := ((u.pow n.val).left (section19 a b i j k)).trans ((s i j k).right (a^n.val))
    have q := (p.ox.add_exponents i n).right (b^j.val)
    apply ((((e.trans m).trans q).trans (s (i+n) j (k-n*j)).symm)).mono
    unfold flatX
    linarith only [w]
  · have e := ((v.pow n.val).left (section19 a b i j k)).trans ((s i j k).right (b^n.val))
    rw [mul_assoc (a^i.val) (b^j.val)] at e
    have q := (p.oy.add_exponents j n).left (a^i.val)
    apply ((e.trans q).trans (s i (j+n) k).symm).mono
    unfold flatY
    linarith only [w]

#print axioms chart
#print axioms commuting
end
end MIPStar.Connes.Phase3Obstruction.Oriented
