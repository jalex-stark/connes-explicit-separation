import Deprecated.Connes.Phase3Gap.BayDual
import Deprecated.Connes.Phase3Gap.BayMotion
import Deprecated.Connes.Phase3Gap.SashTurn

/-! Assemble the full first-sign transport and the partial second
comparison without assuming that the two columns commute. -/
namespace MIPStar.Connes.Phase3Gap.Bay
open Square Matrix AltPort Weft
open Tight (slim slim_proj)
open Win (sign)
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {ε : ℝ}
  {c : Play n m} {s : Code n m} {x : Fin n} {z : Rule n m}
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

theorem motion (g : valid c s) (u : Weft.Trial (play c s) T ε) (e : s x = some z) :
    ∃ W : U k, Step (3*ε/2) T T (Clip.reflect (part_proj (u.P x) z.fst true)) W := by
  obtain ⟨_,a,_,_,f,_⟩ := fit c s g e
  unfold anchor at f
  cases ep : z.extra with
  | none =>
    simp only [ep] at f
    refine ⟨(u.Q z.left).spin (fun b => sign b z.i),?_⟩
    rw [← reflect]
    have t := (test u x z.left a z.fst).signs (fun i => sign i z.fst)
      (fun b => sign b z.i) (fun _ _ v => v) f
    exact t.mono (by linarith only [u.pos])
  | some r =>
    rcases r with ⟨y,w⟩
    simp only [ep] at f
    exact ⟨_,combined u f.1 f.2⟩

theorem turn (g : valid c s) (u : Weft.Trial (play c s) T ε) (e : s x = some z) :
    size (Phase3Weft.comm (u.P x) (u.P z.row) z.fst z.bit T) ≤ 120*ε/32 := by
  obtain ⟨_,_,b,t,_,h,w,_⟩ := fit c s g e
  obtain ⟨W,v⟩ := motion g u e
  have q : Square.Close (17*ε/192) (part (u.P z.row) z.bit true*T) (T*part (u.Q z.right) z.j true) := by
    apply Branch.mirror true u.pos
    intro i j bad
    exact u.test _ _ t i j (Bool.eq_false_iff.mpr (fun v => bad (h _ _ v)))
  have r : Square.Close (4*ε/32) (part (u.P x) z.snd true * (part (u.P x) z.fst true*T))
      (part (u.P x) z.fst true*T*part (u.Q z.right) z.j true) := by
    apply Sash.limited u.pos
    intro i j a' b'
    apply u.test _ _ b i j
    simp [play,e,b,a',w,b']
  have p := u.pos
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  have f := comm_bound (slim (u.P x) z.fst) (slim (u.P z.row) z.bit)
    (part_proj (u.P x) z.snd true) (part_proj (u.Q z.right) z.j true)
    (T:=T) (a:=3*ε/2) (b:=17*ε/192) (c:=4*ε/32) (W:=W)
    (by simpa only [slim_proj] using v) (by simpa only [slim_proj] using q)
    (by simpa only [slim_proj] using r)
  simp only [slim_proj] at f
  exact f.trans (by linarith only [sq_nonneg ε])

#print axioms motion
#print axioms turn
end
end MIPStar.Connes.Phase3Gap.Bay
