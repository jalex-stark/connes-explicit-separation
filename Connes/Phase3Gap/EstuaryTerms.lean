import Connes.Phase3Gap.PointDelta
import Connes.Phase3Gap.RiseTurn
import Connes.Phase3Gap.EstuaryTriple
import Connes.Phase3Gap.EstuaryTurn
import Connes.Phase3Gap.EstuaryShear

/-! Reconstruct the four retained letters directly. Every suffix cost
uses a proved partner before the two sides are projected to a weight. -/
namespace MIPStar.Connes.Phase3Gap.Estuary
open Square Crest Crown ConnesSeven Point Estuary Cyclic BlockBias
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 65536
variable {d k : ℕ} {Z : Rect d k} {η : ℝ} {X : Fin 24 → U d} {Y : Fin 24 → U k}

theorem power {X : Fin 20 → U d} :
    let g := Lift (Saber.restore X)
    g 18 = g 0*g 0*g 0 := by
  change Narrow.still (diag (X 0 * X 0 * X 0)) =
    Narrow.still (diag (X 0))*Narrow.still (diag (X 0))*Narrow.still (diag (X 0))
  rw [Narrow.still_mul,Narrow.still_mul,Rise.diag_add,Rise.diag_add]

def keep (X : Fin 24 → U d) : Base d := ⟨X 0,X 1,X 2,X 3⟩

theorem compact {x y z : U d} {n : ℕ} (h : Bound Z η n (x*y*x⁻¹*y⁻¹) z) :
    Bound Z η n (ck x y) z := by rw [formula]; exact h

theorem messages (m : ∀ i, Moves Z η (three i) (X i) (Y i)) (p : 0 ≤ η) :
    Send (keep X) (keep Y) Z (1020935*η) := by
  have up (i : Fin 24) (e : three i ≤ 1020935) : Step (1020935*η) Z Z (X i) (Y i) := by
    simpa only [Nat.cast_ofNat] using (m i).weaken e p
  exact ⟨up 0 (by decide),up 1 (by decide),up 2 (by decide),up 3 (by decide)⟩

theorem terms (p : 0 ≤ η) (m : ∀ i, Moves Z η (three i) (X i) (Y i))
    (h : EstuaryFlags.Full (Bound Z η) X (-1))
    (s : Core (Bound Z η 2884032) (X 10) (X 0) (X 1) (X 18))
    (pow : X 18 = X 0*X 0*X 0) :
    Terms (keep X) (fun i => Bound Z η (i*480672)) := by
  let B := keep X
  let C := keep Y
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
  have b := h.c0.strip (m 4)
  have c := (Point.conj b my).trans (h.c1.strip (m 5))
  have d1 := (Point.conj c mr).trans (h.c4.strip (m 6))
  have e := Point.conj c mr.inv
  rw [show ad (X 1)⁻¹ (X 5) = (X 1)⁻¹*X 5*X 1 by rw [ad,inv_inv]] at e
  have u := rot m h
  have ab := triangle h.c33 h.c12 (m 11)
  have n := (comm ea b ma mb).trans (ab.strip (m 11))
  have pp := (comm et u mt mu).trans ((shear m h).strip (m 8))
  have v : Bound Z η 0 B.v ((X 1)⁻¹*X 2*X 1) := by
    change Bound Z η 0 (ad (X 1)⁻¹ (X 2)) _
    rw [ad,inv_inv]
    exact Bound.same _ _ _
  have qq := (comm u v mu mv).trans ((second m h).strip (m 9))
  have z : Bound Z η 382133 B.z (X 10) := by
    change Bound Z η 382133 ((X 3)^3) (X 10)
    rw [pow_succ,pow_two]
    exact h.c2.strip (m 10)
  have za := (comm z ea mz ma).trans (compact s.lamp_a)
  have back := goBack (B:=B) (C:=C) za ma my
  have init := comm back ea mc ma
  rw [spinBack B] at init
  have walk : Bound Z η 5233348 (ad (X 3)⁻¹ (X 11)) (X 12) := by
    rw [ad,inv_inv]
    exact h.c25.strip (m 12)
  have hh := (init.trans (Point.conj n my.inv)).trans walk
  have jj := (comm b d1 mb md).trans (joins (h.c26.strip (m 23))
    (h.c27.strip (m 13)) (m 4) (m 6))
  have z0 := (comm hh jj (ckStep mc ma) (ckStep mb md)).trans
    (joins (h.c28.strip (m 22)) (h.c29.strip (m 15)) (m 12) (m 13))
  have z1 := (Point.conj d1 mt).trans (h.c24.strip (m 15))
  have l := (Point.conj z mt).trans (h.c30.strip (m 14))
  have g := (act d1 l md ml).trans (h.c31.strip (m 16))
  constructor
  · have last := s.ord
    rw [pow] at last
    rw [show X 0*X 0*X 0*(X 0*X 0*X 0)*(X 0*X 0*X 0*(X 0*X 0*X 0))*
        (X 0*X 0*X 0*(X 0*X 0*X 0))*X 0 = X 0 ^ 19 by simp only [pow_succ,pow_zero,one_mul,mul_assoc]] at last
    exact last.weaken (by decide) p
  · change Bound Z η _ ((X 1)^3) 1
    rw [pow_succ,pow_two]
    exact h.c9.weaken (by decide) p
  · exact (compact s.rot).weaken (by decide) p
  · exact ((comm er b mr mb).trans (compact h.c10)).weaken (by decide) p
  · exact ((comm c d1 mc md).trans (compact h.c11)).weaken (by decide) p
  · exact za.weaken (by decide) p
  · exact ((comm z er mz mr).trans (compact s.lamp_r)).weaken (by decide) p
  · exact ((comm n ea mn ma).trans (compact (na m h))).weaken (by decide) p
  · exact ((comm n b mn mb).trans (compact h.c14)).weaken (by decide) p
  · exact ((comm et pp mt mp).trans (compact (switch h.c16 (m 8)))).weaken (by decide) p
  · exact ((comm u pp mu mp).trans (compact h.c19)).weaken (by decide) p
  · exact (((comm qq pp mq mp).trans ((qp h).strip (m 7))).trans u.symm).weaken (by decide) p
  · exact (compact h.c20).weaken (by decide) p
  · exact ((comm et b mt mb).trans (compact h.c21)).weaken (by decide) p
  · exact ((comm et c mt mc).trans (compact h.c22)).weaken (by decide) p
  · exact ((comm et e mt me).trans (compact (central_e m h))).weaken (by decide) p
  · exact (z1.trans z0.symm).weaken (by decide) p
  · exact ((comm g l mg ml).trans (compact h.c32)).weaken (by decide) p

#print axioms messages
#print axioms terms
end
end MIPStar.Connes.Phase3Gap.Estuary
