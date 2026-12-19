import Connes.Phase3Small.Coding

/-! A magic frame with the error charged to each whole bit projection.
This measures the information that is passed down the center paths. -/
namespace MIPStar.Connes.Phase3Small
open Square AltPort Matrix
open Win (sign colsign)
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

structure Snap (T : Rect d k) (ε : ℝ) where
  p : J → Obs d
  q : J → Obs k
  pos : 0 ≤ ε
  link : ∀ (i j : J) (s : Bool), Square.Close (ε/2)
    ((p i).pick (fun a => decide (sign a j = s)) * T)
    (T * (q j).pick (fun b => decide (colsign b j i = s)))

namespace Snap
variable (g : Snap T ε)

abbrev u (i j : J) := (g.p i).row j
abbrev v (i j : J) := (g.q j).col j i

theorem signed (p : Obs d) (c : Bits) :
    (p.spin c).val = 1 - (2:ℂ) • p.pick (fun i => decide (c i = true)) := by
  apply p.ext
  intro i
  change p.eval (fun i => pm (c i)) * _ = _
  rw [sub_mul,smul_mul_assoc,one_mul,Obs.pick,Obs.at_right,Obs.at_right]
  cases c i <;> simp [pm,bit,two_smul]

theorem mate (i j : J) : Step ε T T (g.u i j) (g.v i j) := by
  have h := g.link i j true
  rw [Step,L,R,u,v,Obs.row,Obs.col,signed,signed,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,Square.Close,sub_sub_sub_cancel_left,
    ← smul_sub,size,rectHSNorm_smul,Complex.norm_ofNat,rectHSNorm_sub_comm]
  unfold Square.Close size at h
  linarith

def Third (a b c : J) : Prop := a ≠ b ∧ b ≠ c ∧ a ≠ c
instance (a b c : J) : Decidable (Third a b c) := by unfold Third; infer_instance

theorem other : ∀ i j : J, i ≠ j → ∃ m : J, Third i j m := by decide
theorem cycle {i j m : J} (h : Third i j m) : Third j m i :=
  ⟨h.2.1,h.2.2.symm,h.1.symm⟩
theorem rev {i j m : J} (h : Third i j m) : Third m j i :=
  ⟨h.2.1.symm,h.1.symm,h.2.2.symm⟩
theorem flip {i j m : J} (h : Third i j m) : Third j i m :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

def odd (j : J) : Bool := decide (j = 2)

theorem row {j m n : J} (h : Third j m n) (i : J) :
    g.u i j * g.u i m = g.u i n := by
  rw [u,u,u,Obs.row,Obs.row,Obs.row,Obs.spin_mul]
  apply congrArg (g.p i).spin
  exact funext ((by decide : ∀ j m n, Third j m n → ∀ a, (sign a j ^^ sign a m) = sign a n) j m n h)

theorem col {i h l : J} (a : Third i h l) (j : J) :
    g.v i j * g.v h j = twist (odd j) (g.v l j) := by
  rw [v,v,v,Obs.col,Obs.col,Obs.col,Obs.spin_mul,twist]
  split
  next p =>
    rw [← Obs.spin_not]
    apply congrArg (g.q j).spin
    exact funext ((by decide : ∀ i h l j, Third i h l → odd j = true →
      ∀ b, (colsign b j i ^^ colsign b j h) = !(colsign b j l)) i h l j a p)
  next p =>
    apply congrArg (g.q j).spin
    exact funext ((by decide : ∀ i h l j, Third i h l → ¬ odd j = true →
      ∀ b, (colsign b j i ^^ colsign b j h) = colsign b j l) i h l j a p)

theorem act (b : Bool) (r : U k) (Y : Rect d k) :
    R (twist b r) Y = pm b • R r Y := by
  cases b <;> simp [twist,pm,R_neg]

#print axioms mate
#print axioms row
#print axioms col
end Snap
end
end MIPStar.Connes.Phase3Small
