module

public import Connes.ResidueMove

@[expose] public section
/-! RESIDUE §3. Obtain all 25 ordered pairs by exact conjugation of
representatives and at most two changes of generators. -/
namespace MIPStar.Connes.Residue
open Crown Crown.Grid ConnesSeven ThomGame.Analysis

variable {d : ℕ} {a b c r : UnitaryMatrix d} {δ : ℝ}

theorem representatives (ab : Clean δ a b) (bc : Clean δ b c) (ca : Close δ δ c a)
    (ra : Near δ (ck r a) 1) (rb : Near δ (ck r b) 1) (cy : Near δ (r^3) 1)
    (cd : Near δ (ck c (ad r c)) 1) (i j : Fin 5) :
    Close δ (2*δ) (![a,b,c,ad r c,ad r⁻¹ c] i) (![a,b,c,ad r c,ad r⁻¹ c] j) := by
  have hd := cy.pos
  have m : δ ≤ 2*δ := by linarith only [hd]
  have t : δ + δ ≤ 2*δ := by linarith
  have u : 0 ≤ 2*δ := by linarith only [hd]
  have oc := bc.oy
  have od := (bc.conj r).oy
  have oe := (bc.conj r⁻¹).oy
  have a1 := ab.close u
  have a2 := bc.close u
  have a3 := ca.mono m
  have ar := Near.ad_self.mpr (Near.ck_one.mp ra)
  have br := Near.ad_self.mpr (Near.ck_one.mp rb)
  have e (x : UnitaryMatrix d) := (Near.refl x).mono hd
  have a4 := (ca.rotate r (e _) ar).mono t
  have a5 := ((bc.symm.close hd).rotate r (e _) br).mono t
  have a6 := (ca.rotate r⁻¹ (e _) (Near.ad_inv.mp ar).symm).mono t
  have a7 := ((bc.symm.close hd).rotate r⁻¹ (e _) (Near.ad_inv.mp br).symm).mono t
  have g : Clean δ c (ad r c) := ⟨oc,od,Or.inr cd⟩
  have a8 := g.close u
  have a9 : Close δ (2*δ) (ad r c) (ad r⁻¹ c) :=
    ⟨_,_,g.conj r,(Near.refl _).mono u,(ad_twice cy c).symm⟩
  have a10 := (g.conj r⁻¹).close u
  rw [ad_cancel'] at a10
  have dd {x : UnitaryMatrix d} (o : Near δ (x^19) 1) : Close δ (2*δ) x x :=
    Clean.close ⟨o,o,Or.inl (Pair.diag hd _)⟩ u
  fin_cases i <;> fin_cases j
  · exact dd ab.ox
  · exact a1
  · exact a3.symm
  · exact a4.symm
  · exact a6.symm
  · exact a1.symm
  · exact dd bc.ox
  · exact a2
  · exact a5.symm
  · exact a7.symm
  · exact a3
  · exact a2.symm
  · exact dd oc
  · exact a8
  · exact a10.symm
  · exact a4
  · exact a5
  · exact a8.symm
  · exact dd od
  · exact a9
  · exact a6
  · exact a7
  · exact a10
  · exact a9.symm
  · exact dd oe

#print axioms representatives
end MIPStar.Connes.Residue
