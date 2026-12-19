import Connes.Phase3Small.TackMeasure

namespace MIPStar.Connes.Phase3Small.Tack
open Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
open Tide (plain slim slim_proj)
open Harbor (Rates alice bob matchCost)
open Loft (charge)
open Fern (Seed prices)
open Dock (Aim seen)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {a₀ : Aim l m t} {j : Job l m t} {Z : Fin t → Seed m t} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
    (ready : Ready (w:=w) τ r s u c a₀ j Z L)
set_option maxHeartbeats 1500000

include ready
theorem pass (b : I) :
    size (part (seen D a₀ j.witness) 1 (!(sign b 1))*T*
      box j (bob D) j.column b) ≤ 75000*δ := by
  have cor := ready.2.2.2.2.1
  have nx := (ready.2.1 _ cor.1.symm).1
  rw [cor.2.1] at nx
  obtain ⟨ℓ,z,y,e,f,g,_⟩ := ready.2.2.2.1
  have E : (matchCost (w:=w) τ r j.control (s.p.y (Fin.castAdd t j.column)):ℝ) ≤ 112000 :=
    by exact_mod_cast e
  have F : (matchCost (w:=w) τ r (s.p.x j.witness) (s.p.y (Fin.natAdd m j.source)):ℝ) ≤ 99000 :=
    by exact_mod_cast f
  have G : 283*(Ivy.branch (w:=w) τ r s j.witness j.column : ℝ) ≤ 13000*2000 :=
    by exact_mod_cast g
  simp only [box,if_true,seen,if_neg nx]
  refine signal (plain (D.a j.control)) _ _ _ D.nonneg ?_ ?_ ?_ b
  · exact (Fern.link D _ _ _ _ _ ℓ).mono (by linarith only [mul_le_mul_of_nonneg_right E D.nonneg])
  · exact (Harbor.same D _ _ _ _ z).mono (by linarith only [mul_le_mul_of_nonneg_right F D.nonneg])
  · have p := Ivy.cut D _ _ _ _ y
    simp only [slim_proj] at p
    exact p.mono (by linarith only [mul_le_mul_of_nonneg_right G D.nonneg])

theorem spin :
    let z := u.moved j.source
    size (comm (seen D a₀ z.first.index) (seen D a₀ z.last.index)
      z.first.axis z.last.axis T) ≤ 53000*δ := by
  have cor := ready.2.2.2.2.1
  obtain ⟨k,i,v,_,_⟩ := ready.2.1 _ cor.1.symm
  simp only [seen,if_neg k,if_neg i]
  have l := Fern.comm_price D _ _ v
  have e : (Loft.charge (w:=w) τ r s u j.source (prices Z j.source):ℝ) ≤ (53000*2000)^2 :=
    by exact_mod_cast ready.2.2.2.1.2.2.2.2.2.2
  have p := D.nonneg
  exact (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    (l.trans (by unfold prices at e; linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg δ)]))

#print axioms pass
#print axioms spin
end
end MIPStar.Connes.Phase3Small.Tack
