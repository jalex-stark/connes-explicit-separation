import Connes.Phase3Gap.PointDelta
import Connes.Phase3Gap.FoldRows
import Deprecated.Connes.Phase3Gap.FastFoldLinks
import Deprecated.Connes.SixGate

/-! Recover the four base unitaries with their true motion charges.
The order-three and rotation tests do not need a substitution. -/
namespace MIPStar.Connes.Phase3Gap.FastFold
open Square Crest Crown ConnesSeven Point
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 65536
variable {d k : ℕ} {Z : Rect d k} {η : ℝ} {X : Fin 27 → U d} {Y : Fin 27 → U k}

theorem messages (m : ∀ i, Moves Z η (fee i) (X i) (Y i)) :
    Send (first X) (first Y) Z (29*η) := by
  have f (i : Fin 27) (h : fee i = 29) : Step (29*η) Z Z (X i) (Y i) := by
    simpa only [Moves,h,Nat.cast_ofNat] using m i
  exact ⟨f 0 rfl,f 1 rfl,f 2 rfl,f 3 rfl⟩

theorem terms (p : 0 ≤ η) (m : ∀ i, Moves Z η (fee i) (X i) (Y i))
    (h : Readings (Bound Z η) X (-1)) :
    Terms (first X) (fun i => Bound Z η (i*161)) := by
  let B := first X
  let C := first Y
  have ea := Bound.same Z η B.a
  have er := Bound.same Z η (X 1)
  have et := Bound.same Z η (X 2)
  have ma := m 0
  have mr := m 1
  have mt := m 2
  have my := m 3
  have mb := adStep my ma
  have mc := adStep my mb
  have md := adStep mr mc
  have me := adStep mr.inv mc
  have mu := adStep mr mt
  have mv := adStep mr.inv mt
  have mz := cubeStep my
  have mn := ckStep ma mb
  have mp := ckStep mt mu
  have mq := ckStep mu mv
  have ml := adStep mt mz
  have mg := adStep md ml
  have c := (Point.conj h.b my).trans h.c
  have d1 := (Point.conj c mr).trans h.d
  have e := (Point.conj c mr.inv).trans h.e
  have n := (comm ea h.b ma mb).trans (joins h.m h.n ma (m 4))
  have pp := (comm et h.u mt mu).trans (joins h.o h.p mt (m 8))
  have qq := (comm h.u h.v mu mv).trans (joins h.s h.q (m 8) (m 9))
  have za := (comm h.z ea mz ma).trans h.za
  have back := goBack (B:=B) (C:=C) za ma my
  have init := comm back ea mc ma
  rw [spinBack B] at init
  have hh := (init.trans (Point.conj n my.inv)).trans h.h
  have jj := (comm h.b d1 mb md).trans (joins h.db h.j (m 4) (m 6))
  have z0 := (comm hh jj (ckStep mc ma) (ckStep mb md)).trans (joins h.w h.move (m 14) (m 15))
  have z1 := (Point.conj d1 mt).trans h.f
  have l := (Point.conj h.z mt).trans h.l
  have g := (act d1 l md ml).trans h.g
  have a3 := cubeStep ma
  have a6 := a3.mul a3
  have k := (h.i.mul h.i a3).trans h.k
  have u := (((k.mul k a6).mul k a6).right ma)
  rw [show (X 0)^3*(X 0)^3*((X 0)^3*(X 0)^3)*((X 0)^3*(X 0)^3)*X 0 = X 0 ^ 19 by group,
    ← pow_two,← pow_succ] at u
  constructor
  · exact (u.trans h.a19).weaken (by decide) p
  · exact h.r3.weaken (by decide) p
  · exact h.ra.weaken (by decide) p
  · exact ((comm er h.b mr mb).trans h.rb).weaken (by decide) p
  · exact ((comm c d1 mc md).trans h.cd).weaken (by decide) p
  · exact za.weaken (by decide) p
  · exact ((comm h.z er mz mr).trans h.zr).weaken (by decide) p
  · exact ((comm n ea mn ma).trans h.na).weaken (by decide) p
  · exact ((comm n h.b mn mb).trans h.nb).weaken (by decide) p
  · exact ((comm et pp mt mp).trans h.tp).weaken (by decide) p
  · exact ((comm h.u pp mu mp).trans h.up).weaken (by decide) p
  · exact (((comm qq pp mq mp).trans (joins h.x h.qp (m 11) (m 10))).trans h.u.symm).weaken
      (by decide) p
  · exact h.ta.weaken (by decide) p
  · exact ((comm et h.b mt mb).trans h.tb).weaken (by decide) p
  · exact ((comm et c mt mc).trans h.tc).weaken (by decide) p
  · exact ((comm et e mt me).trans h.te).weaken (by decide) p
  · exact (z1.trans z0.symm).weaken (by decide) p
  · exact ((comm g l mg ml).trans h.bad).weaken (by decide) p

theorem sharp {r : ℕ} (s : Attempt Fold65.table Z η) (ht : size Z = 1)
    (q : 292*η ≤ tiny r) : Point.Witness (tiny r) := by
  have v : 1/2 ≤ size s.Z+32*η := s.frame.concentrated ht
  have x : 39/100 ≤ size s.Z := by linarith only [v,q,tiny_one r]
  have e := mul_le_mul_of_nonneg_right x (tiny_pos r).le
  have g := mirror_all s
  apply Point.normalize (η:=η) (J:=161) (by linarith only [x]) (messages g)
    (terms s.pos g (gather g (cycles s)))
  · linarith only [e,q,s.pos]
  · push_cast
    linarith only [e,q,s.pos]

end
end MIPStar.Connes.Phase3Gap.FastFold
