import Connes.Phase3Small.BeamFirst
import Connes.Phase3Small.SwitchRow

namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix
open Duo (Site)
open Double (Test bitA bitB cut)
open Nine (twice read_pull)
open SwitchRow (row)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}

def priceAt (u v : Site) := units (flip u) (flip v)

def Profile (s : Aligned w c T (88*δ)) : Prop :=
  ∀ (u v : Site), w.link u v → ∀ b : Bool,
    Square.Close ((priceAt u v : ℝ)*δ) ((cut (s.p u) (bitA (w.w.col v))).P b*T)
      (T*(cut (s.q v) (bitB (w.w.col v) (w.w.row u))).P b)

theorem profile (s : Packet w c T δ) (p : Sector.Peak s.rates) (h : energy s.rates ≤ 4*δ^2)
    (r : Orbit.Transfer (Beam.gauge s p)) (eff : Efficient r) : Profile (first s p h r) := by
  intro u v e b
  simp only [first,cut,twice,Orbit.Transfer.left,Orbit.Transfer.right,read_pull]
  apply Square.Close.mono _ (local_cost p h s.pos (flip u) (flip v))
  apply eff.priced _ _ _ _ (near _ _ e.1) b s.pos
  intro i j e'
  rw [twice,twice,Beam.cell]
  apply s.toRaw.preimage
  intro a t ha ht
  rw [Frame.test,decide_eq_false_iff_not]
  rintro ⟨l,y,h₁,h₂,h₃,_⟩
  exact e' (ha.symm.trans ((e.2.1 l _ h₁).symm.trans (h₃.trans ((e.2.2 y _ h₂).trans ht))))

def table (i j : J) := ![![17,17,17],![52,206,52],![52,156,52]] i j

def uses (w : Frame) (u v a z : Site) (n : ℕ) :=
  (w.link u v ∧ priceAt u v ≤ n) ∨
  (w.bridge u v a z ∧ priceAt u z + priceAt a z + priceAt a v ≤ n)

instance (w : Frame) (u v a z : Site) (n : ℕ) : Decidable (uses w u v a z n) := by
  unfold uses
  infer_instance

def Fits (r : w.Centers) : Prop :=
  ∀ i j : J, uses w (r.x (row i)) (r.y j) (if i=1 then (1,3) else (2,0))
    (if i=1 then (2,0) else (1,0)) (table i j)

instance (r : w.Centers) : Decidable (Fits r) := by unfold Fits; infer_instance

variable {s : Aligned w c T (88*δ)} (h : Profile s) (hd : 0 ≤ δ)
include h hd

theorem along (u v a z : Site) (n : ℕ) (e : uses w u v a z n) (b : Bool) :
    Square.Close (↑n*δ) ((cut (s.p u) (bitA (w.w.col v))).P b * T)
      (T * (cut (s.q v) (bitB (w.w.col v) (w.w.row u))).P b) := by
  rcases e with ⟨e,c⟩|⟨⟨e,f,h₁,h₂,h₃⟩,c⟩
  · exact (h u v e b).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast c) hd)
  have x := h u z h₁ b
  have y := h a z h₂ b
  have t := h a v h₃ b
  rw [f] at x
  rw [e,f] at y
  rw [e] at t
  apply ((x.trans y.symm).trans t).mono
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) hd

#print axioms profile
#print axioms along
end
end MIPStar.Connes.Phase3Small.Beam
