import Connes.Phase3Small.BeamProfile

open MIPStar.Connes.Phase3Small

/-! A complete report on D keeps both signs. Choose the three
centers so that eight of the nine central links are single edges.
The ninth is joined through the two sites numbered seven. -/
open MIPStar.Connes.Phase3Small.Beam (uses along Profile priceAt)
namespace MIPStar.Connes.Phase3Gap.DPrice
open Square Matrix Finset
open Win (sign colsign)
open Double (Test)
open Duo (edge)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}

def row := Equiv.refl J
def labels (_ : J) := Equiv.refl I
def shift (g : Snap T δ) := g

theorem rectangle (g : Snap T δ) (i j : J) (a b : I) :
    ((shift g).p (row i)).P a * T * ((shift g).q j).P (labels j b) =
      (g.p i).P a * T * (g.q j).P b := rfl

theorem cross {i j : J} {a b : I} (h : edge (i,a) (j,b)) :
    edge (row i,a) (j,labels j b) := h

def central (i j : J) := ![![17,17,17],![52,52,52],![184,52,52]] i j

def Fits (r : w.Centers) : Prop :=
  ∀ i j : J, uses w (r.x i) (r.y j) (1,3) (1,3) (central i j)

instance (r : w.Centers) : Decidable (Fits r) := by unfold Fits; infer_instance

def rate (i j : J) := 2*central (row.symm i) j

theorem bill : ∀ j : J, (∑ b, ∑ a, rate a b) + rate 0 j ≤ 1024 ∧ rate 0 j ≤ 34 ∧
    2 * (∑ i, rate i j) + (∑ b, rate 0 b) ≤ 1114 := by decide +kernel

variable {s : Aligned w c T (88*δ)} (h : Profile s) (hd : 0 ≤ δ) (r : w.Centers) (f : Fits r)

include h hd f in
theorem step (i j : J) (b : Bool) :
    Square.Close ((central i j : ℝ)*δ)
      ((Double.cut (s.p (r.x i)) (Double.bitA j)).P b*T)
      (T*(Double.cut (s.q (r.y j)) (Double.bitB j i)).P b) := by
  have a := along h hd _ _ _ _ _ (f i j) b
  rw [r.rx,r.cy] at a
  exact a

include h hd f in
theorem support (i j : J) (b : Bool) :
    Square.Close (↑(rate i j)*δ/2)
      (((shift (s.square r)).p i).pick (fun a => decide (sign a j = b))*T)
      (T*((shift (s.square r)).q j).pick (fun a => decide (colsign a j i = b))) := by
  have t := step h hd r f (row.symm i) j b
  rw [shift,Aligned.square,pick_obs,pick_obs]
  exact t.mono (by simp only [rate,Nat.cast_mul,Nat.cast_ofNat]; linarith)
def inner : Gauge (shift (s.square r)) (512*δ) (17*δ) (557*δ) where
  ρ i j := ↑(rate i j)*δ
  a := mul_nonneg (by norm_num) hd
  b := mul_nonneg (by norm_num) hd
  c := mul_nonneg (by norm_num) hd
  mate i j := from_pick _ i j (support h hd r f i j true)
  shift j := by
    have a : (∑ b, ∑ i, (rate i b : ℝ)) + rate 0 j ≤ 1024 := by exact_mod_cast (bill j).1
    simp only [massCost,colCost,← Finset.sum_mul,← add_mul,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right a hd]
  keep j b := by
    have a : (rate 0 j : ℝ) ≤ 34 := by exact_mod_cast (bill j).2.1
    exact (support h hd r f 0 j b).mono (by linarith only [mul_le_mul_of_nonneg_right a hd])
  fix j := by
    have a : 2 * (∑ i, (rate i j : ℝ)) + (∑ b, (rate 0 b : ℝ)) ≤ 1114 := by
      exact_mod_cast (bill j).2.2
    simp only [colCost,rowCost,← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right a hd]

#print axioms inner
end
end MIPStar.Connes.Phase3Gap.DPrice

namespace MIPStar.Connes.Phase3Gap.DPrice
open Square Matrix
open Duo (Site)
open Double (Test bitA bitB cut)

open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

theorem pair {A B : M d} {C D : M k} {ε η : ℝ}
    (a : IsStarProjection A) (f : IsStarProjection D)
    (h : Square.Close ε (A*T) (T*C)) (l : Square.Close η (B*T) (T*D)) :
    Square.Close (ε+η) (A*B*T) (T*(C*D)) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc T]
  have s := l.lproj a
  rw [← Matrix.mul_assoc _ T] at s
  exact (s.trans (h.rproj f)).mono (by linarith)

def leg (p : Frame) (u v : Site) : ℕ := if p.link u v then priceAt u v else 264

def left (r : p.Centers) (u : Site) :=
  leg p u (r.y (p.a u).1) + leg p u (r.y (p.a u).2)
    + central (p.w.row u) (p.a u).1 + central (p.w.row u) (p.a u).2

def right (r : p.Centers) (v : Site) :=
  leg p (r.x (p.b v).1) v + leg p (r.x (p.b v).2) v
    + central (p.b v).1 (p.w.col v) + central (p.b v).2 (p.w.col v)

variable {s : Aligned p c T (88*δ)} (q : Profile s) (hd : 0 ≤ δ) (r : p.Centers) (f : Fits r)

include q in
theorem pass (u v : Site) (e : p.path u v) (b : Bool) :
    Square.Close ((leg p u v : ℝ)*δ)
      ((cut (s.p u) (bitA (p.w.col v))).P b * T)
      (T*(cut (s.q v) (bitB (p.w.col v) (p.w.row u))).P b) := by
  unfold leg
  split
  · exact q u v (by assumption) b
  exact (s.along u v e b).mono (by norm_num; linarith)

include q hd f

theorem from_left (u : Site) (a : I) :
    Square.Close ((left r u : ℝ)*δ)
      ((report (s.p (r.x (p.w.row u))) (p.left u)).P (p.left u a) * T)
      ((report (s.p u) (p.left u)).P (p.left u a) * T) := by
  have h := pass q u _ (r.first u).1 (bitA (p.a u).1 a)
  have k := pass q u _ (r.first u).2 (bitA (p.a u).2 a)
  have h' := step q hd r f (p.w.row u) (p.a u).1 (bitA (p.a u).1 a)
  have k' := step q hd r f (p.w.row u) (p.a u).2 (bitA (p.a u).2 a)
  rw [r.cy] at h k
  rw [splitA,splitA]
  have x := pair (Meter.proj _ _) (Meter.proj _ _) h k
  have y := pair (Meter.proj _ _) (Meter.proj _ _) h' k'
  exact (y.trans x.symm).mono (by unfold left; push_cast; linarith)

theorem from_right (v : Site) (b : I) :
    Square.Close ((right r v : ℝ)*δ)
      (T * (report (s.q (r.y (p.w.col v))) (p.right v)).P (p.right v b))
      (T * (report (s.q v) (p.right v)).P (p.right v b)) := by
  have h := pass q _ v (r.last v).1 (bitB (p.w.col v) (p.b v).1 b)
  have k := pass q _ v (r.last v).2 (bitB (p.w.col v) (p.b v).2 b)
  have h' := step q hd r f (p.b v).1 (p.w.col v) (bitB (p.w.col v) (p.b v).1 b)
  have k' := step q hd r f (p.b v).2 (p.w.col v) (bitB (p.w.col v) (p.b v).2 b)
  rw [r.rx] at h k
  rw [splitB,splitB]
  have x := pair (Meter.proj _ _) (Meter.proj _ _) h k
  have y := pair (Meter.proj _ _) (Meter.proj _ _) h' k'
  exact (y.symm.trans x).mono (by unfold right; push_cast; linarith)

#print axioms from_left
#print axioms from_right
end
end MIPStar.Connes.Phase3Gap.DPrice
