module

public import Connes.WordPush.Smooth
public import Connes.Direct.Test

@[expose] public section
/-!
# Correcting whole words

The inverse letters need not have simultaneous corrections. The
uniform action bound and the correction lemma give a unitary in
the commutant for each whole word at a cost independent of its
length, up to the channel tolerance times that length.
-/
namespace MIPStar.Connes.WordPush

open Crown ThomGame.Analysis
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X Y Z : CMatrix d} {r e : ℝ}

open Terminal (Regular Profile)
variable {β : ℝ} {H : Fin 5 → UnitaryMatrix d} {G : Fin 9 → UnitaryMatrix d}
variable {p : Profile} {A B : StarSubalgebra ℂ (CMatrix d)}

open Matrix ConnesSeven ConnesALT ConnesRound
variable {δ : ℝ}

structure Inputs (H : Fin 5 → UnitaryMatrix d) (G : Fin 9 → UnitaryMatrix d) (β : ℝ) : Prop where
  lamps : Thermal.Ready H β
  full : Thermal.Ready G β
  sub : ∀ i, H i ∈ Set.range G
  press : Push H G β

theorem Inputs.nonneg (t : Inputs H G β) : 0 ≤ β := by
  obtain ⟨_,_,_,c⟩ := t.full
  exact c.beta_nonneg

theorem correct [NeZero d] (hp : Direct.Admissible p) (t : Inputs H G β)
    (b : Regular p G B) (w : List (Fin 9)) :
    ∃ v : UnitaryMatrix d, (∀ Z ∈ B, v.val * Z = Z * v.val) ∧
      Near (2*(512*p.energy + (2+6*w.length)*β)) (word G w) v := by
  have := hp.energy
  have := t.nonneg
  obtain ⟨v,hv,he⟩ := Block.correct B (word G w)
    (e:=512*p.energy + (2+6*w.length)*β) (by positivity) (by
      intro x hx
      rw [sq_comm]
      exact pow_le_pow_left₀ (disp_pos _ _)
        (word_bound t.full b hx (matrixOpNorm_unitary_le _) w) _)
  exact ⟨v,hv,Near.of_sq (by positivity) he⟩

theorem rotate (hp : Direct.Admissible p) (t : Inputs H G β)
    (b : Regular p G B) (u : UnitaryMatrix d) (hu : u.val ∈ B)
    (hy : matrixOpNorm Y ≤ 1) (hh : ∀ i, disp (H i) Y ≤ r) :
    ∀ i, disp (H i) (act u Y) ≤ r + 12*p.energy := by
  intro i
  obtain ⟨k,hk⟩ := t.sub i
  have h : disp (H i) u.val ≤ 6*p.energy := by
    rw [←hk]
    exact Direct.low hp b hu (matrixOpNorm_unitary_le _) k
  have hn : Near (6*p.energy) (H i*u) (u*H i) := by
    rw [disp_eq] at h
    exact h
  have ha := (Near.ad_inv.mp (Near.ad_self.mpr hn.symm)).symm
  rw [← inv_inv u,disp_ad]
  linarith only [hh i,ha.disp hy]

theorem signed (hp : Direct.Admissible p) (t : Inputs H G β)
    (a : Regular p H A) (b : Regular p G B) (w : List (Fin 9))
    {v : UnitaryMatrix d} (hv : Near δ (word G w) v)
    (hr : 2*δ + (256*p.energy + (1+10369*w.length)*β) +
      (p.price*(5*β+12*p.energy) + p.distance) ≤ r) :
    Direct.Signed A B v r := by
  intro u hu x hx
  have xn := matrixOpNorm_unitary_le x
  obtain ⟨Y,hy,hd,hh⟩ := push t.lamps t.press xn w
  obtain ⟨Z,hz,_,he⟩ := Direct.to_alg hp a ((act_op u Y).le.trans hy)
    (rotate hp t b u hu hy hh)
  change ∃ z ∈ A, q (act u (act v x.val) - z) ≤ _
  have h := triangle (act u (act v x.val)) (act u Y) Z
  rw [←map_sub,act_norm] at h
  have h' := triangle (act v x.val) (act (word G w) x.val) Y
  exact ⟨Z,hz,(hs_le_iff.mp (h.trans (by
    linarith only [h',hv.symm.action xn,hd,he,a.energy x.val hx xn,hr]))).1⟩

end
end MIPStar.Connes.WordPush
