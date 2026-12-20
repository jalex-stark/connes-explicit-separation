import Connes.Phase3Obstruction.DawnWalk

/-! In each noncommuting pair the section uses a chosen copy
of the first generator. Pay to replace it only once, after taking
the n-th power. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
open Atlas (Section)
open Model (conjugateMul)
open Compass (advance)
noncomputable section
set_option maxHeartbeats 870000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y z : UnitaryMatrix d} {a b v h o μ δ : ℝ}

def ModelAt (D : CMatrix d) (x y z : UnitaryMatrix d) (a b v h o μ δ : ℝ) : Prop :=
  ∃ r l m, Section D l m a b v h o ∧ disp r D ≤ μ ∧ WeightedNear D δ x (ad r l) ∧
    y = ad r m ∧ z = ad r l

def toll (v o μ δ : ℝ) := 3*o+36*v+76*μ+9*δ

def fee (a b v h o μ δ : ℝ) (n j k : F) :=
  roll a b v h o j*arc n+toll v o μ δ+delta b v h o n j k+a*advance n j k

theorem copy (p : ModelAt D x y z a b v h o μ δ) (dx : disp x D ≤ μ)
    (ox : WeightedNear D o (x^19) 1) (n i j k : F) :
    WeightedNear D (fee a b v h o μ δ n j k-36*μ) (word (head z y) y i j k*x^n.val)
      (word (head z y) y (i+n) j (k-n*j)) := by
  obtain ⟨r,l,m,f,g,t,w,e⟩ := p
  have o' := ad_move f.ox r
  rw [ad_pow] at o'
  have s := North.signed t dx ox (o'.mono (by linarith only [g])) n
  have u := turnNear (forward f n i j k) r
  simp only [word,head,conjugateMul,ad_pow,ad_ck,←w,←e] at u
  rw [←e] at s
  apply ((s.left _).trans u).mono
  unfold fee toll
  linarith only [g]

theorem both (p : ModelAt D x y z a b v h o μ δ) (dx : disp x D ≤ μ)
    (ox : WeightedNear D o (x^19) 1) (n i j k : F) :
    WeightedNear D (fee a b v h o μ δ n j k) (word (head z y) y i j k*x^n.val)
        (word (head z y) y (i+n) j (k-n*j)) ∧
    WeightedNear D (fee a b v h o μ δ n j (k+n*j)) (word (head z y) y i j k*(x^n.val)⁻¹)
        (word (head z y) y (i-n) j (k+n*j)) := by
  have t := (copy p dx ox n (i-n) j (k+n*j)).symm.right (x^n.val)⁻¹
  rw [sub_add_cancel,add_sub_cancel_right,mul_inv_cancel_right,disp_inv] at t
  exact ⟨(copy p dx ox n i j k).mono (by linarith only [(disp_pos _ _).trans dx]),
    t.mono (by linarith only [disp_digit dx n])⟩

#print axioms both
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide
