import Connes.Phase3Small.TwigMeasure

/-! Restore both gated comparisons at row 33. Unlike rows 34 and
43 the additional tests both preserve the control bit. -/
namespace MIPStar.Connes.Phase3Small.Twig
open Square Matrix Weft AltPort
open Win (sign side)
open Braid.Frame (table)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}
    (s : Attempt page T ε) (x : Fin 51) (y : Fin 31) (a b : I)
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

def Safe : Prop := ∀ x y, y ∈ table.choices x →
    ∀ a b, table.check x y a b = false → (spare x y = false ∨ sign a (axis x) = true) →
      size ((s.P x).P a*T*(s.Q y).P b) ≤ ε

theorem straight (p : page.color y = 2)
    (e : ∀ i j, page.check (page.X 0) y i j = true → sign i 2 = sign j 0) :
    Square.Close ε ((control s).val*(T*(s.Q y).P b))
      ((T*(s.Q y).P b)*((s.Q y).row 0).val) := by
  have h := (s.test _ _ (page.first y)).signs (fun i => sign i 2)
    (fun j => sign j 0) (by rw [p]; exact fun _ _ t => t) e
  have v := Square.Close.rproj h ((s.Q y).proj b)
  change Square.Close _ ((control s).val*T*(s.Q y).P b)
    (T*((s.Q y).row 0).val*(s.Q y).P b) at v
  have w : ((s.Q y).row 0).val * (s.Q y).P b = (s.Q y).P b * ((s.Q y).row 0).val :=
    ((s.Q y).at_right _ _).trans ((s.Q y).at_left (fun i => pm (sign i 0)) b).symm
  rw [Matrix.mul_assoc,Matrix.mul_assoc T,w,← Matrix.mul_assoc T] at v
  exact v.mono (by linarith)

def answer := if x = 33 then reread (s.P x) (control s) a else (s.P x).P a

theorem complete : ∑ a, (answer s x a)ᴴ * answer s x a = 1 := by
  by_cases e : x = 33
  · simp only [answer,e,if_true,total]
  · simp only [answer,e,if_false,(s.P x).ok.adj,(s.P x).ok.idem,(s.P x).ok.total]

theorem negative (P : Obs d) : part P 0 false = P.P 0 + P.P 1 := by
  unfold part Obs.pick Obs.eval
  rw [Fin.sum_univ_four]
  change (1:ℂ) • P.P 0 + (1:ℂ) • P.P 1 + (0:ℂ) • P.P 2 + (0:ℂ) • P.P 3 = _
  simp

theorem missing (p : Safe s) (h : y ∈ table.choices 33)
    (z : table.check 33 y a b = false) (v : sign a 0 = false) :
    size (reread (s.P 33) (control s) a*T*(s.Q y).P b) ≤ 802*ε := by
  by_cases l : y = 8
  · subst y
    have f : ∀ a b, sign a 0 = false → table.check 33 8 a b = false →
        table.check 33 8 0 b = false ∧ table.check 33 8 1 b = false := by decide
    obtain ⟨i,j⟩ := f _ _ v z
    have u := p _ _ h _ _ i (.inl rfl)
    have w := p _ _ h _ _ j (.inl rfl)
    have m : Square.Close (2*ε) (part (s.P 33) 0 false*T*(s.Q 8).P b) 0 := by
      rw [Square.Close,sub_zero,negative,Matrix.add_mul,Matrix.add_mul]
      exact (rectHSNorm_add_le _ _ _).trans (by linarith only [u,w])
    have q := (m.left (control s)).lproj (part_proj (s.P 33) 2 (sign a 2))
    rw [Square.Close,Matrix.mul_zero,Matrix.mul_zero,sub_zero] at q
    rw [reread,v,if_neg (by decide)]
    simp only [Matrix.mul_assoc] at q ⊢
    exact q.trans (by linarith only [s.pos])
  have f : ∀ y ∈ table.choices 33, y ≠ 8 → page.color y = 2 ∧
      (∀ i j, page.check (page.X 0) y i j = true → sign i 2 = sign j 0) ∧
      ∀ a b, table.check 33 y a b = false → table.check 33 y (flip a) b = false := by decide +kernel
  obtain ⟨c,t,hf⟩ := f _ h l
  have i := (inactive _ _ a v (alert s)).rproj ((s.Q y).proj b)
  have j := (straight s y b c t).lproj ((s.P 33).proj (flip a))
  rw [Matrix.mul_assoc ((s.P 33).P (flip a)), Matrix.mul_assoc (control s).val T] at i
  rw [← Matrix.mul_assoc _ (T*(s.Q y).P b),← Matrix.mul_assoc ((s.P 33).P (flip a)) T] at j
  have L := (i.trans j).bound
  have w := p _ _ h _ _ (hf _ _ z) (.inr (by change sign (flip a) 0 = true; rw [flip0,v]; rfl))
  simp only [size,rectHSNorm_mul_unitary] at L w ⊢
  exact L.trans (by linarith only [w])

theorem cost (p : Safe s) (h : y ∈ table.choices x) (z : table.check x y a b = false)
    (t : Birch.spare x y = false ∨ sign a 1 = true) :
    size (answer s x a*T*(s.Q y).P b) ≤ 802*ε := by
  unfold answer
  split
  · rename_i e
    subst x
    cases v : sign a 0
    · exact missing s y a b p h z v
    · rw [active _ _ _ v]
      exact (p _ _ h _ _ z (.inr v)).trans (by linarith only [s.pos])
  · rename_i e
    have q : spare x y = false ∨ sign a (axis x) = true := by
      simpa [spare,axis,e] using t
    exact (p x y h a b z q).trans (by linarith only [s.pos])

#print axioms missing
#print axioms cost
end
end MIPStar.Connes.Phase3Small.Twig
