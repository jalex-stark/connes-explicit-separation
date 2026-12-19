import Connes.Phase3Small.MastDelivery
import Connes.Phase3Wing.KnollMix

namespace MIPStar.Connes.Phase3Wing.Knoll.Mast
open Phase3Small
open Square Matrix Weft
open Win (sign)
open Tide (slim slim_proj)
open Harbor (Rates alice bob)
open Phase3Small.Mast (Aim Tests Near pin asObs part_code)
open Mux (Meter)
open Phase3Weft (comm)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
   {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ α β : ℝ} (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
   (a : Aim l m t)

theorem branch {a b c : ℝ} {B : M k} (p u v : Meter Bool d) (q : Meter Bool k)
    (i : Bool) (a0 : IsStarProjection B)
    (f : Square.Close a (p.P i*T) (T*B))
    (g : Square.Close b (u.P true*(T*B)) (T*B*q.P true))
    (hc : 0 ≤ c) (bill : 4*((a/2+b)^2+a^2) ≤ c^2) :
    Square.Close c ((Dock.project (Dock.block p u v i)).P true*(T*B)) (T*B*q.P true) := by
  have ei := f.rproj a0
  rw [Matrix.mul_assoc T,a0.isIdempotentElem.eq,Matrix.mul_assoc] at ei
  have j : size (p.P (!i)*(T*B)) ≤ a := by
    rw [Phase3Gap.complement p i, Matrix.sub_mul,Matrix.one_mul]
    exact ei.symm
  have z := Knoll.bound p u v q i _ j g
  apply (Dock.round q (Dock.herm _ _ _ _) (a:=c/2) ?_).mono (by linarith)
  rw [Square.Close]
  exact (sq_le_sq₀ (AltPort.rectHSNorm_nonneg _ _) (by positivity : 0 ≤ c/2)).mp
    (by linarith only [z,bill])

set_option maxHeartbeats 2000000
theorem price (p q : Meter Bool d) (u : Meter Bool k)
    {S : M d} {B C E F : M k}
    (hs : IsStarProjection S) (e : IsStarProjection E) (h : IsStarProjection F)
    (s : Square.Close (19000*δ) (p.P true*T) (T*u.P true))
    (m : Square.Close (28000*δ) (T*B+T*C) T)
    (v : Square.Close (66600*δ) (q.P true*(T*B)) (T*E))
    (ww : Square.Close (71600*δ) (q.P true*(T*C)) (T*F))
    (f : Square.Close (24000*δ) (S*(p.P true*(T*B))) (p.P true*(T*E)))
    (g : Square.Close (29000*δ) (S*(p.P true*(T*C))) (p.P true*(T*F))) :
    size (q.P true*p.P true*T-p.P true*q.P true*T)^2 ≤ (486000*δ)^2 := by
  have z := Knoll.weak p q hs m v ww f g
  rw [← Matrix.mul_assoc] at v ww
  have t := Phase3Gap.Fork.combined (q.proj true) e h m v ww
  apply (Dock.comm_bound p q hs (Dock.shift p u s) t z).trans
  linarith only [sq_nonneg δ]

theorem delivery (tests : Tests (w:=w) τ r s u c a) :
    Near D a true (bob D (Fin.castAdd t a.high)) 66600 ∧
    Near D a false (bob D (Fin.castAdd t a.low)) 71600 ∧
    Square.Close (19000*δ) (part (alice D a.main) a.primary true*T)
      (T*part (bob D (Fin.castAdd t a.first)) 1 true) ∧
    size (comm (alice D a.main) (asObs (pin D a) a.aux) a.primary a.aux T)^2 ≤ (486000*δ)^2 := by
  obtain ⟨s',a₁,a₂,b₁,b₂,g₁,g₂⟩ := tests
  have pos := D.nonneg
  have f := Dock.agree D _ _ _ _ _ s' true
  have e := Phase3Small.Mast.cross D _ _ _ _ _ _ a₁
  have h := Phase3Small.Mast.cross D _ _ _ _ _ _ a₂
  have p := Phase3Small.Mast.slice D _ _ _ _ _ b₁
  have q := Phase3Small.Mast.slice D _ _ _ _ _ b₂
  have z := Phase3Small.Mast.joined _ _ e h
  have left : Near D a true (bob D (Fin.castAdd t a.high)) 66600 := by
    have t := branch (c:=66600*δ) (b:=(25000:ℝ)*δ) (slim (Tide.plain (D.a a.ctrl)) a.aux) (slim (alice D a.pos) a.aux) (slim (alice D a.neg) a.aux)
      (slim (bob D (Fin.castAdd t a.high)) 1) a.on (part_proj (bob D (Fin.castAdd t a.high)) 0 true) e
      (by simpa only [slim_proj,Nat.cast_ofNat] using p) (by positivity)
      (by simp only [Nat.cast_ofNat]; linarith only [sq_nonneg δ])
    unfold Near pin
    simp only [slim_proj,Matrix.mul_assoc] at t
    exact t
  have right : Near D a false (bob D (Fin.castAdd t a.low)) 71600 := by
    have t := branch (c:=71600*δ) (b:=(24000:ℝ)*δ) (slim (Tide.plain (D.a a.ctrl)) a.aux) (slim (alice D a.neg) a.aux) (slim (alice D a.pos) a.aux)
      (slim (bob D (Fin.castAdd t a.low)) 1) (!a.on) (part_proj (bob D (Fin.castAdd t a.low)) 0 false) h
      (by simpa only [slim_proj,Nat.cast_ofNat] using q) (by positivity)
      (by simp only [Nat.cast_ofNat]; linarith only [sq_nonneg δ])
    rw [Phase3Small.Mast.swap] at t
    unfold Near pin
    simp only [slim_proj,Matrix.mul_assoc] at t
    exact t
  have l := Phase3Small.Mast.gate D _ _ _ _ _ _ g₁
  have m := Phase3Small.Mast.gate D _ _ _ _ _ _ g₂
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
end MIPStar.Connes.Phase3Wing.Knoll.Mast
