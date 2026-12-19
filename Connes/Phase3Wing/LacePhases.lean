import Connes.Phase3Wing.LaceBridge
import Connes.Phase3Wing.LaceCover

/-! Close the missing tests in both orders. The test on 30 is
recovered first to transport the control to the test on 29. -/
namespace MIPStar.Connes.Phase3Wing.Lace.Line
open Foil Matrix AltPort Square Trit Clip Prism Cross Taper.Line
noncomputable section
variable {d k : ℕ} {δ α β : ℝ} {T : Rect d k} {Q : Clip.Bits 61 k} {X : Fin 98 → Obs d}
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

theorem turn (ev : Actual scheme T X Q δ) (n : 0 ≤ δ) (m : Trace T Q δ) :
    Arc T Q 1 30 (14000000*δ) := by
  have j := Clip.read_raw ev
  let p := active_proj (X 21)
  let s := active_proj (X 64)
  let u := active_proj (X 63)
  have a : Square.Close (3*δ) (active (X 21)*T) (T*Clip.read Q (49,0)) := (j 21).key
  have b : Square.Close (3*δ) (active (X 64)*T) (T*Clip.read Q (2,0)) := (j 64).key
  have c : Square.Close (3*δ) (active (X 63)*T) (T*Clip.read Q (1,0)) := (j 63).key
  have l := (meet_slot ((j 21).tests (10,0) (by decide)) (Clip.proj Q _)).symm.trans
    (meet_slot ((j 21).tests (30,0) (by decide)) (Clip.proj Q _))
  have left : Square.Close (10*δ)
      (T*Clip.read Q (49,0)*Clip.read Q (10,0)) (T*Clip.read Q (49,0)*Clip.read Q (30,0)) :=
    l.mono (by linarith)
  have e := Balance.rung good seed ev n
  obtain ⟨z,h⟩ := Layer.obtain_model good e 0 (by decide)
  have t := h.near (30,0) (2,0) 86 rfl
  have w := h.near (49,0) (1,0) 73 rfl
  have same (i : Fin 61) (a : (find i).stage ≤ 1) : standin Q find 1 0 i = Q i := if_pos a
  simp only [Clip.read,same 30 (by decide),same 2 (by decide)] at t
  simp only [Clip.read,same 49 (by decide),same 1 (by decide)] at w
  have right := Lace.across (Clip.proj Q (2,0)) (Clip.proj Q (49,0))
    (Clip.proj Q (10,0)) (Clip.proj Q (30,0)) p a (dual s (Clip.proj Q _) b)
    (m.a49t2 0 0) (m.a10t2 0 0)
    (show Square.Close (108*(644*δ)) _ _ from t) left
  apply Lace.make_arc
  exact Lace.chain (Clip.proj Q _) (Clip.proj Q (49,0)) (Clip.proj Q (10,0)) (Clip.proj Q _)
    p u a c w (m.a10t1 0 0) left (right.mono (by linarith only [n]))

theorem phases (ev : Actual scheme T X Q δ) (n : 0 ≤ δ) (g : Registers T Q (57000*δ))
    (p q r s : Fin 61) (x y : Bool) (i j : Fin 98)
    (a : (scheme i).key = (p,Trit.bit x)) (b : (q,Trit.bit y) ∈ (scheme i).tests)
    (c : (r,Trit.bit (x ^^ y)) ∈ (scheme i).tests)
    (d : linked (scheme j) s r = true) (f : linked (cut scheme find 1 i) p q = true)
    (e : (find s).stage ≤ 0)
    (u : Arc T Q s p (α*δ)) (v : Arc T Q s q (β*δ)) (rle : α+β ≤ 18350000)
    (c₁ : (find p).stage ≤ 1) (c₂ : (find q).stage ≤ 1) :
    Foil.Law T Q p q r (23000000*δ) ∧ Foil.Law T Q q p r (23000000*δ) := by
  have base := layer_zero good (straight n ev)
  obtain ⟨P,z,cp⟩ := base.copy s e
  have ls := dual z (Clip.proj Q (s,0)) cp
  have raw := Clip.read_raw ev
  have j₁ := (raw i).tests _ b
  have j₂ := (raw i).tests _ c
  rw [a] at j₁ j₂
  have l := (meet_slot j₁ (Clip.proj Q _)).symm.trans (meet_slot j₂ (Clip.proj Q _))
  have k := Line.near (i:=j) (x:=(r,Trit.bit (x ^^ y))) (y:=(s,0)) raw g (by
    simp only [linked,Bool.or_eq_true] at d ⊢
    exact d.symm)
  have left : Square.Close (10*δ)
      (T*Clip.read Q (p,Trit.bit x)*Clip.read Q (q,Trit.bit y))
      (T*Clip.read Q (p,Trit.bit x)*Clip.read Q (r,Trit.bit (x ^^ y))) := l.mono (by linarith)
  have right := Lace.across (Clip.proj Q (s,0)) (Clip.proj Q (p,Trit.bit x)) (Clip.proj Q _)
    (Clip.proj Q _) (active_proj (X i)) j₁.key ls (u 0 _) (v 0 _)
    (show Square.Close (108*(21112*δ)) _ _ from k) left
  have e := Balance.rung good seed ev n
  obtain ⟨_,h⟩ := Layer.obtain_model good e 0 (by decide)
  have t := h.near (p,Trit.bit x) (q,Trit.bit y) i f
  simp only [Clip.read,standin,if_pos c₁,if_pos c₂] at t
  have cap := mul_le_mul_of_nonneg_right rle n
  rw [add_mul] at cap
  have m := Foil.pair (η:=23000000*δ) (Clip.proj Q _) left right
    (show Square.Close (108*(644*δ)) _ _ from t)
    (by linarith only [n]) (by linarith only [n,cap]) (by linarith only [n,cap])
  refine ⟨Foil.law x y m.1,Foil.law y x ?_⟩
  rw [Bool.xor_comm y x]
  exact m.2

#print axioms turn
#print axioms phases
end
end MIPStar.Connes.Phase3Wing.Lace.Line
