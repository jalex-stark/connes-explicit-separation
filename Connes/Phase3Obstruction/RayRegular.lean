import Connes.Phase3Obstruction.RayRows
import Connes.Phase3Obstruction.CometTotal
import Connes.Phase3Obstruction.MercurySix

/-! Refine the precision profile of Weighted.Interface and ATCutPad.Shift.
The rotation order gets a tighter bound than the lamps, while the three
long shear tests get an independent, larger allowance. -/
namespace MIPStar.Connes.Phase3Obstruction.Ray
open AltPort Crown Weighted ConnesSeven Heat ATCutPad ATCutPad.Independent
variable {d : ℕ} {B : Six d} {δ : ℝ}
set_option maxHeartbeats 1200000

structure Regular (B : Six d) (δ : ℝ) : Prop where
  oa : Near δ (B.a^19) 1
  ob : Near δ (B.b^19) 1
  oc : Near δ (B.c^19) 1
  cycle : Near (δ/8) (B.r^3) 1
  ra : Near δ (ck B.r B.a) 1
  rb : Near δ (ck B.r B.b) 1
  cd : Near δ (ck B.c B.d1) 1
  na : Near δ (ck (ck B.a B.b) B.a) 1
  nb : Near δ (ck (ck B.a B.b) B.b) 1
  ca : Near δ (ck (ck B.c B.a) B.a) 1
  cc : Near δ (ck (ck B.c B.a) B.c) 1
  bc : Near δ (ck (ck B.b B.c) B.c) 1
  bb : Near δ (ck (ck B.b B.c) B.b) 1
  tp : Near (9/2*δ) (ck B.t B.p) 1
  up : Near (9/2*δ) (ck B.u B.p) 1
  qp : Near (9/2*δ) (ck B.q B.p) B.u
  ta : Near (3*δ) (ck B.t B.a) 1
  tb : Near (3*δ) (ck B.t B.b) 1
  tc : Near (3*δ) (ck B.t B.c) 1
  te : Near (3*δ) (ck B.t B.e) 1
  move : Near (3*δ) (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))

theorem Regular.cyc (g : Regular B δ) : Near δ (B.r^3) 1 :=
  g.cycle.mono (by linarith only [g.oa.pos])

theorem Regular.strong (g : Regular B δ) : B.Strong (9/2*δ) := by
  constructor
  · exact g.oa.mono (by linarith only [g.oa.pos])
  · exact g.ob.mono (by linarith only [g.oa.pos])
  · exact g.oc.mono (by linarith only [g.oa.pos])
  · exact g.cycle.mono (by linarith only [g.oa.pos])
  · exact g.ra.mono (by linarith only [g.oa.pos])
  · exact g.rb.mono (by linarith only [g.oa.pos])
  · exact g.cd.mono (by linarith only [g.oa.pos])
  · exact g.na.mono (by linarith only [g.oa.pos])
  · exact g.nb.mono (by linarith only [g.oa.pos])
  · exact g.ca.mono (by linarith only [g.oa.pos])
  · exact g.cc.mono (by linarith only [g.oa.pos])
  · exact g.bc.mono (by linarith only [g.oa.pos])
  · exact g.bb.mono (by linarith only [g.oa.pos])
  · exact g.tp
  · exact g.up
  · exact g.qp
  · exact g.ta.mono (by linarith only [g.oa.pos])
  · exact g.tb.mono (by linarith only [g.oa.pos])
  · exact g.tc.mono (by linarith only [g.oa.pos])
  · exact g.te.mono (by linarith only [g.oa.pos])
  · exact g.move.mono (by linarith only [g.oa.pos])

theorem Regular.pad [NeZero d] (g : Regular B δ) : Regular (padded B) δ := by
  constructor
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.oa
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.ob
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.oc
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.cycle
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.ra
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.rb
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.cd
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.na
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.nb
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.ca
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.cc
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.bc
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.bb
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.tp
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.up
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.qp
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.ta
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.tb
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.tc
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.te
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.move

#print axioms Regular.strong
#print axioms Regular.pad
end MIPStar.Connes.Phase3Obstruction.Ray
