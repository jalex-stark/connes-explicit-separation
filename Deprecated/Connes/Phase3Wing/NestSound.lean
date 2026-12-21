import Connes.Phase3Wing.NestGame
import Deprecated.Connes.Phase3Wing.Block
import Deprecated.Connes.Phase3Gap.Bridge
import Deprecated.Connes.BlockWing.SpanCheck

/-! Reject a finite strategy by extracting a strategy for the original
rectangular game. Only the second square uses paths of length three. -/
namespace MIPStar.Connes.Phase3Wing.Nest
open Square Phase3Gap BlockWing.Span Matrix AltPort Finset Crown Amplify Mux
open Tradeoff.SingleRect (embedJ embedK face_embedJ reply_embedK)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16384
variable {a d k : ℕ} {T : Rect d k}

theorem reject {P : Slot → Meter I d} {Q : Slot → Meter K k}
    (fb : Refutes scheme a)
    (E : Errors live payload P Q T (334000*tiny (a+19))) (ht : size T = 1) : False := by
  have scale : 334000*tiny (a+19) ≤ tiny a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (334000:ℝ) ≤ 2^19) (tiny_pos _).le).trans
      (tiny_mul (by omega))
  let X : Fin (49 * 2) → Obs _ := fun i =>
    (P (x (Pack.place i))).obs (embedJ ∘ Pack.fold (Pack.branch i))
  let R : Clip.Bits 61 _ := fun j => (Q (y j)).obs embedK
  have hu : ∀ q ∈ Clip.rules scheme, ∀ i t, q.accept i t = false →
      size (Trit.face (X q.x) i * T * Trit.reply (R q.y) t) ≤ tiny a := by
    intro q hq i t bad
    rw [face_embedJ,reply_embedK]
    obtain ⟨u0, hu0⟩ := Pack.fold_surj (Pack.branch q.x) i
    have hpair := Pack.rect_bad scheme hq (a:=u0) (b:=t) (by rw [hu0,bad])
    have hc := layout _ hpair.1
    have hhit := E.hit (x (Pack.place q.x)) (y q.y) hc
      (Pack.fold (Pack.branch q.x)) id i t (by
        intro a0 b0 ha0 hb0
        change b0 = t at hb0
        simp only [payload,first,last]
        exact (Pack.rect_bad scheme hq (by rw [ha0,hb0,bad])).2)
    have hid : ((Q (y q.y)).post id).P t = (Q (y q.y)).P t := by
      simp [Meter.post,Meter.bunch]
    rw [hid] at hhit
    exact hhit.trans scale
  exact fb (X:=X) (Q:=R) ht hu

theorem extract {P : Site → Meter (I × I) d} {Q : Site → Meter (I × K) k}
    (ha : 6 ≤ a) (fb : Refutes scheme a) (ht : size T = 1)
    (u : Errors active (inner.check payload) P Q T (281*tiny (a+19))) : False := by
  have a0 := (tiny_pos (a+19)).le
  have v : 2^25*tiny (a+19) ≤ tiny 0 := tiny_mul (by omega)
  have big : 5000*(2*(3*(283/200*(281*tiny (a+19))))) ≤ 1 := by
    apply le_trans _ (v.trans (tiny_one _))
    linarith only [a0]
  have price : 254*(3*(283/200*(281*tiny (a+19)))) +
      72*(283/200*(281*tiny (a+19))) + 3*(281*tiny (a+19)) ≤
      334000*tiny (a+19) := by linarith only [a0]
  obtain ⟨U,A,B,hU,j⟩ := bridged u u.links paths u.links.hop
    (fun x y => paths.first _ y) ht big price
  exact reject fb j hU

theorem miss {C : Corr I I (Fin 55) (Fin 32)} (hc : C.IsProb)
    (hs : 1 - game.toGame.winProb C ≤ tiny ((a+19)*2+4)) (i j : I) :
    missProb game.toGame C i j ≤ 2^4 * tiny ((a+19)*2+4) := by
  have hp := positive
  have h := Square.at_le (fun i j => mul_nonneg (game.toGame.μ_nonneg i j)
    (Square.miss_nonneg (G:=game.toGame) hc i j)) i j
  rw [Square.all_misses hp.ne' hc,Game.μ,unit_weights,div_mul_eq_mul_div,one_mul,div_le_iff₀ hp] at h
  apply h.trans
  rw [mul_comm,total]
  exact mul_le_mul (by norm_num) hs
    (sub_nonneg.mpr (game.toGame.winProb_le_one hc)) (by positivity)

theorem bound (ha : 6 ≤ a) (fb : Refutes scheme a) :
    game.qValue ≤ 1 - tiny ((a+19)*2+4) := by
  change game.toGame.qValue ≤ _
  apply game.toGame.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! bad
  obtain ⟨d,k,_,_,T,P,R,ht,hp,hr,hc⟩ :=
    Mux.asymmetric (A:=I) (B:=I) (α:=Fin 55) (β:=Fin 32) S
  let P' : I → Meter (Fin 55) d := fun x => ⟨P x,hp x⟩
  let R' : I → Meter (Fin 32) k := fun y => ⟨R y,hr y⟩
  have hm := miss (a:=a) S.corr_isProb (sub_le_comm.mp bad.le)
  obtain ⟨U,P'',R'',hu,he⟩ := first_layer outer (inner.check payload) (recv left 55)
    (fun _ => bobEquiv.symm) (G:=game.toGame) spec S.corr_isProb
    (r:=a+19) (w:=4) (by omega) hm P' R' hc ht
  exact extract ha fb hu he

end
end MIPStar.Connes.Phase3Wing.Nest
