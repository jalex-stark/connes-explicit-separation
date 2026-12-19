import Connes.Phase3Wing.HeddleScore
import Connes.Phase3Wing.TwillRouted

/-! Numerical score for a rectangular payload with a binary Bob reply,
including the exact number of question pairs. -/
namespace MIPStar.Connes.Phase3Wing.Heddle.Rectangular
open Phase3Gap
open Square Matrix AltPort Finset Mux Crown Tradeoff.SingleRect
open Twill.Route (grid)
noncomputable section
variable {QA QB h w d k r b : ℕ} {T : Rect d k} {δ C : ℝ}
  {p : Plan QA QB h w} {s : Pack.Layout h w}

def Reads (s : Pack.Layout h w) (C : ℝ) : Prop :=
  ∀ {d k r : ℕ} {T : Rect d k} {X : Fin (h*2) → Obs d} {Q : Clip.Bits w k} {δ : ℝ},
    Actual s T X Q δ → 0 ≤ δ → size T = 1 → C*δ ≤ tiny r → Point.Witness (tiny r)

theorem read
    {P : SlotA QA → Meter I d} {Q : SlotB QB → Meter K k}
    (v : p.Valid s) (reader : Reads s C)
    (E : Errors ((grid v).pass full) (p.board s) P Q T δ) (ht : size T = 1)
    (price : C*δ ≤ tiny r) : Point.Witness (tiny r) := by
  let X : Fin (h * 2) → Obs _ := fun i =>
    (P (p.x (Pack.place i))).obs (embedJ ∘ Pack.fold (Pack.branch i))
  let R : Clip.Bits w _ := fun j => (Q (p.y j)).obs embedK
  have hu : ∀ q ∈ Clip.rules s, ∀ i t, q.accept i t = false →
      size (Trit.face (X q.x) i * T * Trit.reply (R q.y) t) ≤ δ := by
    intro q hq i t bad
    rw [face_embedJ, reply_embedK]
    obtain ⟨u0, hu0⟩ := Pack.fold_surj (Pack.branch q.x) i
    have hpair := Pack.rect_bad s hq (a:=u0) (b:=t) (by rw [hu0,bad])
    have hc := v.all _ hpair.1
    have hhit := E.hit (p.x (Pack.place q.x)) (p.y q.y) ⟨trivial,hc⟩
      (Pack.fold (Pack.branch q.x)) id i t (by
        intro a0 b0 ha0 hb0
        change b0 = t at hb0
        simp only [Plan.board,v.first,v.last]
        exact (Pack.rect_bad s hq (by rw [ha0,hb0,bad])).2)
    have hid : ((Q (p.y q.y)).post id).P t = (Q (p.y q.y)).P t := by
      simp [Meter.post,Meter.bunch]
    rw [hid] at hhit
    exact hhit
  exact reader (X:=X) (Q:=R) hu E.pos ht price

theorem bound [NeZero QA] [NeZero QB]
    (v : p.Valid s) (reader : Reads s C) (pc : 36 ≤ C)
    (hb : (QA:ℝ)*QB*(98*C)^2 ≤ (2:ℝ)^b) (deny : ¬ Point.Witness (tiny r)) :
    (p.cgame s).qValue ≤ 1 - tiny (2*r+b) := by
  change (p.cgame s).toGame.qValue ≤ _
  rw [← (p.labels s).q_eq]
  apply (p.played s).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : Fin QA → Meter ReplyA d := fun x => ⟨P x,hp x⟩
  let Q' : Fin QB → Meter ReplyB k := fun y => ⟨Q y,hq y⟩
  have hp : 0 < (p.played s).total := by
    have a0 := NeZero.pos QA
    have b0 := NeZero.pos QB
    rw [p.played_total]
    positivity
  obtain ⟨T',P'',Q'',hn,he,_⟩ := capture (grid v) (p.board s) (fun _ => id)
    (fun _ => id) (G:=p.played s) (fun _ _ _ _ => rfl) S.corr_isProb hp
    (r:=r) (a:=98) (C:=C) (b:=b) (by rw [p.played_total]; exact hb)
    (by linarith only [pc]) (fun _ _ => rfl) (sub_le_comm.mp e.le) P' Q' hr ht
  exact deny (read v reader he hn (scale r (by linarith only [pc])).le)

theorem close [NeZero QA] [NeZero QB] {j : ℕ}
    (old : Tradeoff.SingleRect.Result (p.cgame s) QA QB j) (v : p.Valid s)
    (reader : Reads s C) (pc : 36 ≤ C)
    (hb : (QA:ℝ)*QB*(98*C)^2 ≤ (2:ℝ)^b) (deny : ¬ Point.Witness (tiny r)) :
    Tradeoff.SingleRect.Result (p.cgame s) QA QB (2*r+b) := by
  have q := bound v reader pc hb deny
  exact ⟨old.valid,old.nX,old.nY,old.nA,old.nB,old.weights,old.co,q,
    q.trans_lt (sub_lt_self _ (tiny_pos _))⟩

#print axioms close
end
end MIPStar.Connes.Phase3Wing.Heddle.Rectangular
