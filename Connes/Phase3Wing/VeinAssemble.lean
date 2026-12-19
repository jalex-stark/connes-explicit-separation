import Connes.Phase3Wing.VeinSettle

/-! Guide assembly with a separate allowance for the two activated
layers. Keep the smaller bound for all primary observations. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l n m u : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q (84000*δ)} {s : Scheme l w}
  {s' : Scheme u w} {z : Guide (l+u) w n m} {c : Board n m} {p : Wire.Plan n w}

theorem recover {X : Fin l → Obs d} (raw : Raw T Q X s δ) (h : Verified g s) (e : ∀ i, Ready g (s' i))
    (o : Recipe (l+u) w) (a : allowed (Fin.append s s') o = true) (r : retained l o = true) :
    Ready g (target (Fin.append s s') o) := by
  have y := g.nonneg
  cases o with
  | use i =>
    change Ready g (Fin.append s s' i)
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      obtain ⟨Z,t⟩ := h j
      exact ⟨Z,t.mono (by linarith),t.key.mono (by linarith)⟩
    · intro j
      rw [Fin.append_right]
      exact e j
  | solo p => exact Vein.solo g p
  | both p t i =>
    have le : i.val < l := of_decide_eq_true r
    let j : Fin l := ⟨i.val,le⟩
    change linked (Fin.append s s' i) p.1 t.1 = true at a
    rw [show i = Fin.castAdd u j from rfl,Fin.append_left] at a
    obtain ⟨Z,v,b⟩ := Vein.paired (x:=p) (y:=t) (i:=j) raw g a
    refine ⟨Z,⟨b.mono (by linarith),?_⟩,b⟩
    intro q a
    simp only [target,List.mem_singleton] at a
    subst q
    exact ⟨b.mono (by linarith),v.on.trans (by linarith),v.off.trans (by linarith)⟩

theorem bad {P : Obs d} {D : Request w} (h : Plays T Q P D (24000000*δ))
    (m : Square.Close (40*(84000*δ)) (active P*T) (T*Clip.read Q D.key)) (n : 0 ≤ δ)
    {y : Fin w} {a : J} {b : K} (e : Clip.forbids D y a b = true) :
    size (face P a*T*reply (Q y) b) ≤ 24000000*δ := by
  simp only [Clip.forbids,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.any_eq_true] at e
  rcases e with ⟨rfl,e⟩ | ⟨t,g,rfl,e⟩
  · exact (inactive m e).trans (by linarith)
  · exact cond_bad (h.tests t g) e

theorem play {X : Fin l → Obs d} (raw : Raw T Q X s δ) (h : Verified g s) (e : ∀ i, Ready g (s' i))
    (j : directPairs l z = true) (a : permits (Fin.append s s') z = true)
    (v : Clip.enough (Fin.append s s') z c p = true)
    (d : Refine.Direct c p (Fin.append s s') z) :
    ∃ t : Wire.Play c p T (24000000*δ), Refine.Keys t (40*(84000*δ)) := by
  have n : 0 ≤ δ := by linarith only [g.nonneg]
  choose P hp he using fun x => Vein.recover raw h e (z x) (authorize a x) (directPairs.at_guide j x)
  have fix (r) (q : r ∈ Wire.rules c p) (i j) (v' : r.accept i j = false) :
      size (face (P r.x) i*T*reply (Q r.y) j) ≤ 24000000*δ :=
    Vein.bad (hp r.x) (he r.x) n (clash v q v')
  refine ⟨⟨P,Q,by positivity,fix⟩,by positivity,?_,?_⟩
  · intro x i
    have k := he (mainQ x i)
    rw [d.row] at k
    exact k
  · intro y i
    have k := he (checkQ y i)
    rw [d.box] at k
    exact k

#print axioms play
end
end MIPStar.Connes.Phase3Wing.Vein
