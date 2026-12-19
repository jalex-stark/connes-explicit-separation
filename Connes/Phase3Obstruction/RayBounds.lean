import Connes.Phase3Obstruction.RayRegular

/-! Assemble the tighter profile, adapting the order and displacement
proofs from SixGap.Pairs and CrownTwirlBound and the flat bridges from
CenterMotion. The two spectral inequalities now take different inputs. -/
namespace MIPStar.Connes.Phase3Obstruction.Ray
open AltPort Crown Weighted ConnesSeven Heat ATCutPad ATCutPad.Independent
variable {d : ℕ} {B : Six d} {δ : ℝ}
set_option maxHeartbeats 1200000
open Crown.Grid Residue

theorem Regular.orders (g : Regular B δ) (i : Fin 5) : Near δ ((B.H i)^19) 1 := by
  have rot (r : UnitaryMatrix d) : Near δ ((ad r B.c)^19) 1 := by
    have e := g.oc.conj r
    rwa [ad_pow, ad_one] at e
  fin_cases i
  · exact g.oa
  · exact g.ob
  · exact g.oc
  · exact rot B.r
  · exact rot B.r⁻¹

theorem Regular.series (g : Regular B δ) : Series B.H B.powers δ :=
  ⟨SixGap.sum_pow B,g.orders⟩

theorem Regular.moves (g : Regular B δ) : Moves B (3*δ) :=
  ⟨g.cyc.mono (by linarith only [g.oa.pos]),g.ra.mono (by linarith only [g.oa.pos]),
   g.rb.mono (by linarith only [g.oa.pos]),g.ta,g.tb,g.tc,g.te,g.move⟩

theorem Regular.bridges (g : Regular B δ) : Variance.Bridges B δ := by
  have ab : Clean δ B.a B.b := ⟨g.oa,g.ob,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ⟨g.ob,g.oc,Or.inl ⟨g.bb,g.bc⟩⟩
  have ca : Clean δ B.c B.a := ⟨g.oc,g.oa,Or.inl ⟨g.cc,g.ca⟩⟩
  exact representatives ab bc (ca.close g.oa.pos) g.ra g.rb g.cyc g.cd

theorem Regular.lamp [NeZero d] (g : Regular B δ) : Steep.Bound B.powers (2^11*δ) :=
  Bend.gapMean B.H B.powers (SixGap.markov_powers B) g.orders g.bridges
    (Oriented.targets (a := B.a) (b := B.b) g.cyc g.cd g.oc)

theorem Regular.shear (g : Regular B δ) :
    FiniteMatrixWeakGap B.shears (1/100) ((4096*δ)^2) := by
  have h := g.strong
  rw [show 9/2*δ = 36*(δ/8) by ring] at h
  simpa only [show 32768*(δ/8) = 4096*δ by ring] using other h g.cycle

theorem Regular.permutes (g : Regular B δ) (i : Fin 5) :
    Near δ (ad B.r (B.H i)) (B.H (turn i)) := by
  have p := g.oa.pos
  fin_cases i
  · exact Near.ad_self.mpr (Near.ck_one.mp g.ra)
  · exact Near.ad_self.mpr (Near.ck_one.mp g.rb)
  · exact (Near.refl B.d1).mono p
  · exact (ad_twice g.cycle B.c).mono (by linarith only [p])
  · change Near _ (ad B.r (ad B.r⁻¹ B.c)) B.c
    rw [ad_cancel]
    exact (Near.refl _).mono p

#print axioms Regular.lamp
#print axioms Regular.shear
#print axioms Regular.permutes
end MIPStar.Connes.Phase3Obstruction.Ray
