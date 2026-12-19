import Connes.Phase3Small.MastGate

namespace MIPStar.Connes.Phase3Small.Mast
open Square Matrix Weft
open Win (sign)
open Tide (slim slim_proj)
open Harbor (Rates alice bob)
open Mux (Meter)
open Phase3Weft (comm)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
   {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ α β : ℝ} (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
   (a : Aim l m t)

def pin : Meter Bool d :=
  Dock.project (Dock.block (slim (Tide.plain (D.a a.ctrl)) a.aux)
    (slim (alice D a.pos) a.aux) (slim (alice D a.neg) a.aux) a.on)

def Near (b : Bool) (Q : Obs k) (n : ℝ) :=
  Square.Close (n*δ) ((pin D a).P true*(T*part Q 0 b)) (T*(part Q 0 b*part Q 1 true))

theorem joined (p : Meter Bool d) (b : Bool) {B C : M k}
    (e : Square.Close α (p.P b*T) (T*B))
    (f : Square.Close β (p.P (!b)*T) (T*C)) :
    Square.Close (α+β) (T*B+T*C) T := by
  have h := e.symm.add f.symm
  rw [← Matrix.add_mul,Phase3Gap.complement p b,add_sub_cancel,Matrix.one_mul] at h
  exact h

theorem swap (p u v : Meter Bool d) (b : Bool) :
    Dock.block p v u (!b) = Dock.block p u v b := by
  cases b
  · exact Dock.exchange _ _ _
  · exact (Dock.exchange _ _ _).symm

set_option maxHeartbeats 2000000
theorem price (p q : Meter Bool d) (u : Meter Bool k)
    {S : M d} {B C E F : M k}
    (hs : IsStarProjection S) (e : IsStarProjection E) (h : IsStarProjection F)
    (s : Square.Close (19000*δ) (p.P true*T) (T*u.P true))
    (m : Square.Close (28000*δ) (T*B+T*C) T)
    (v : Square.Close (122000*δ) (q.P true*(T*B)) (T*E))
    (ww : Square.Close (144000*δ) (q.P true*(T*C)) (T*F))
    (f : Square.Close (24000*δ) (S*(p.P true*(T*B))) (p.P true*(T*E)))
    (g : Square.Close (29000*δ) (S*(p.P true*(T*C))) (p.P true*(T*F))) :
    size (q.P true*p.P true*T-p.P true*q.P true*T)^2 ≤ (810000*δ)^2 := by
  have z := Dock.weak p q hs m v ww f g
  rw [← Matrix.mul_assoc] at v ww
  have t := Phase3Gap.Fork.combined (q.proj true) e h m v ww
  apply (Dock.comm_bound p q hs (Dock.shift p u s) t z).trans
  linarith only [sq_nonneg δ]

theorem delivery (tests : Tests (w:=w) τ r s u c a) :
    Near D a true (bob D (Fin.castAdd t a.high)) 122000 ∧
    Near D a false (bob D (Fin.castAdd t a.low)) 144000 ∧
    Square.Close (19000*δ) (part (alice D a.main) a.primary true*T)
      (T*part (bob D (Fin.castAdd t a.first)) 1 true) ∧
    size (comm (alice D a.main) (asObs (pin D a) a.aux) a.primary a.aux T)^2 ≤ (810000*δ)^2 := by
  obtain ⟨s',a₁,a₂,b₁,b₂,g₁,g₂⟩ := tests
  have f := Dock.agree D _ _ _ _ _ s' true
  have e := cross D _ _ _ _ _ _ a₁
  have h := cross D _ _ _ _ _ _ a₂
  have p := slice D _ _ _ _ _ b₁
  have q := slice D _ _ _ _ _ b₂
  have z := joined _ _ e h
  have left : Near D a true (bob D (Fin.castAdd t a.high)) 122000 := by
    have t := combine (slim (Tide.plain (D.a a.ctrl)) a.aux) (slim (alice D a.pos) a.aux) (slim (alice D a.neg) a.aux)
      (slim (bob D (Fin.castAdd t a.high)) 1) a.on (part_proj (bob D (Fin.castAdd t a.high)) 0 true) e
      (by simpa only [slim_proj] using p)
    unfold Near pin
    simp only [slim_proj,Matrix.mul_assoc] at t
    exact t.mono (by norm_num; linarith)
  have right : Near D a false (bob D (Fin.castAdd t a.low)) 144000 := by
    have t := combine (slim (Tide.plain (D.a a.ctrl)) a.aux) (slim (alice D a.neg) a.aux) (slim (alice D a.pos) a.aux)
      (slim (bob D (Fin.castAdd t a.low)) 1) (!a.on) (part_proj (bob D (Fin.castAdd t a.low)) 0 false) h
      (by simpa only [slim_proj] using q)
    rw [swap] at t
    unfold Near pin
    simp only [slim_proj,Matrix.mul_assoc] at t
    exact t.mono (by norm_num; linarith)
  have l := gate D _ _ _ _ _ _ g₁
  have m := gate D _ _ _ _ _ _ g₂
  simp only [slim_proj,Nat.cast_ofNat] at f z l m
  refine ⟨left,right,f,?_⟩
  have k := price (slim (alice D a.main) a.primary) (pin D a)
    (slim (bob D (Fin.castAdd t a.first)) 1) (part_proj (alice D a.main) a.aux true)
    (Fern.both _ _) (Fern.both _ _) (by simpa only [slim_proj] using f)
    (z.mono (by linarith)) left right (by simpa only [slim_proj] using l)
    (by simpa only [slim_proj] using m)
  simpa only [Phase3Weft.comm,Phase3Weft.delta,part_code,slim_proj] using k

#print axioms price
#print axioms delivery
end
end MIPStar.Connes.Phase3Small.Mast
