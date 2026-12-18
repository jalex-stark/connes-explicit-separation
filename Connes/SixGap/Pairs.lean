module

public import Connes.Weighted.Interface

@[expose] public section
/-!
# Central commutators for a five-tuple with independent entries

We follow the rotation argument of CrownPairs. The three initial pairs are
all given here. The largest error occurs rotating the (c,d₁) relation,
where d₁ moves to e up to the order-three error.
-/

namespace MIPStar.Connes.SixGap

open Crown Crown.Grid ThomGame.Analysis Weighted ConnesSeven

variable {d : ℕ} {δ : ℝ} {B : Six d}

theorem orders (g : B.Strong δ) (i : Fin 5) : Near δ ((B.H i)^19) 1 := by
  have rot (r : UnitaryMatrix d) : Near δ ((ad r B.c)^19) 1 := by
    have e := g.oc.conj r
    rwa [ad_pow, ad_one] at e
  fin_cases i
  · exact g.oa
  · exact g.ob
  · exact g.oc
  · exact rot B.r
  · exact rot B.r⁻¹

theorem pairs (g : B.Strong δ) (i j : Fin 5) : Pair (14*δ) (B.H i) (B.H j) := by
  have hd := g.cycle.pos
  have ab : Pair δ B.a B.b := ⟨g.na,g.nb⟩
  have bc : Pair δ B.b B.c := ⟨g.bb,g.bc⟩
  have ca : Pair δ B.c B.a := ⟨g.cc,g.ca⟩
  have ar := Near.ad_self.mpr (Near.ck_one.mp g.ra)
  have br := Near.ad_self.mpr (Near.ck_one.mp g.rb)
  have da := ca.rotate (Near.refl B.d1) ar
  have db := bc.symm.rotate (Near.refl B.d1) br
  have ea := ca.rotate (Near.refl B.e) (Near.ad_inv.mp ar).symm
  have eb := bc.symm.rotate (Near.refl B.e) (Near.ad_inv.mp br).symm
  have cd := Pair.of_comm g.cd
  have de := cd.rotate (Near.refl B.d1) (ad_twice g.cycle B.c)
  have ce : Near 0 (ad B.r⁻¹ B.d1) B.c := by
    rw [Six.d1, ad_cancel']; exact .refl _
  have ec := cd.rotate (Near.refl B.e) ce
  have widen {x y : UnitaryMatrix d} {a : ℝ} (m : Pair a x y) (u : a ≤ 14*δ) :
      Pair (14*δ) x y := m.mono u
  have a1 := widen ab (by linarith only [hd])
  have a2 := widen bc (by linarith only [hd])
  have a3 := widen ca (by linarith only [hd])
  have a4 := widen da (by linarith only [hd])
  have a5 := widen db (by linarith only [hd])
  have a6 := widen ea (by linarith only [hd])
  have a7 := widen eb (by linarith only [hd])
  have a8 := widen cd (by linarith only [hd])
  have a9 := widen de (by linarith only [hd])
  have a10 := widen ec (by linarith only [hd])
  have dd := Pair.diag (show 0 ≤ 14*δ by linarith only [hd]) (d := d)
  fin_cases i <;> fin_cases j
  · exact dd _
  · exact a1
  · exact a3.symm
  · exact a4.symm
  · exact a6.symm
  · exact a1.symm
  · exact dd _
  · exact a2
  · exact a5.symm
  · exact a7.symm
  · exact a3
  · exact a2.symm
  · exact dd _
  · exact a8
  · exact a10.symm
  · exact a4
  · exact a5
  · exact a8.symm
  · exact dd _
  · exact a9
  · exact a6
  · exact a7
  · exact a10
  · exact a9.symm
  · exact dd _

theorem local19 (g : B.Strong δ) (i j : Fin 5) : Local (14*δ) (B.H i) (B.H j) := by
  have m : δ ≤ 14*δ := by linarith only [g.cycle.pos]
  exact ⟨pairs g i j, (orders g i).mono m, (orders g j).mono m⟩

end MIPStar.Connes.SixGap
