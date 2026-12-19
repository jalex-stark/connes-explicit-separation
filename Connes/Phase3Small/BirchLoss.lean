import Connes.Phase3Small.BirchColumn

/-! Fill in the hidden sign on rows 34 and 43 using one more
measurement. The visible tests control all the resulting losses. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Matrix Weft AltPort
open Win (sign side)
open Braid.Frame (table)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}
    (s : Attempt page T ε) (x : Fin 51) (y : Fin 31) (a b : I)
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

def Safe : Prop := ∀ x y, y ∈ table.choices x →
    ∀ a b, table.check x y a b = false → (spare x y = false ∨ sign a 1 = true) →
      size ((s.P x).P a*T*(s.Q y).P b) ≤ ε

def opposite (y : Fin 31) (b : I) := if page.color y = 2 then flip b else b

theorem exchange (r : spare x y = true) (z : table.check x y a b = false) :
    table.check x y (flip a) (opposite y b) = false := by
  revert x y a b
  decide +kernel

theorem retained (c : trimmed x = true) (h : y ∈ table.choices x)
    (r : spare x y = false) (v : sign a 1 = false) (z : table.check x y a b = false) :
    table.check x y 0 b = false ∧ table.check x y 2 b = false := by
  revert x y a b
  decide +kernel

theorem horizontal (p : page.color y = 0)
    (e : ∀ i j, page.check (page.X 0) y i j = true → sign i 0 = sign j 0) :
    Square.Close ε ((control s).val*(T*(s.Q y).P b))
      ((T*(s.Q y).P b)*((s.Q y).row 0).val) := by
  have h := (s.test _ _ (page.first y)).signs (fun i => sign i 0)
    (fun j => sign j 0) (by rw [p]; exact fun _ _ t => t) e
  have v := Square.Close.rproj h ((s.Q y).proj b)
  change Square.Close _ ((control s).val*T*(s.Q y).P b)
    (T*((s.Q y).row 0).val*(s.Q y).P b) at v
  have w : ((s.Q y).row 0).val * (s.Q y).P b = (s.Q y).P b * ((s.Q y).row 0).val :=
    ((s.Q y).at_right _ _).trans ((s.Q y).at_left (fun i => pm (sign i 0)) b).symm
  rw [Matrix.mul_assoc,Matrix.mul_assoc T,w,← Matrix.mul_assoc T] at v
  exact v.mono (by linarith)

theorem transfer (r : spare x y = true) (z : table.check x y a b = false) :
    ∃ V : U k, Square.Close (1250*ε) ((control s).val*(T*(s.Q y).P b))
      ((T*(s.Q y).P (opposite y b))*V.val) := by
  have l : (x = 43 ∧ (y = 11 ∨ y = 30)) ∨ (x = 34 ∧ (y = 4 ∨ y = 25)) :=
    by simpa [spare] using r
  rcases l with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact ⟨_,(horizontal s 11 b rfl (by decide)).mono (by linarith only [s.pos])⟩
  · have k : ∀ a b, table.check 43 30 a b = false →
        OnSide 0 2 (page.color 30) (side (page.col 30) b) := by decide
    exact ⟨_,rotate (c30_02 s) e41_02 (by decide) (k _ _ z) rfl (by decide)⟩
  · exact ⟨_,(horizontal s 4 b rfl (by decide)).mono (by linarith only [s.pos])⟩
  · have k : ∀ a b, table.check 34 25 a b = false →
        OnSide 1 3 (page.color 25) (side (page.col 25) b) := by decide
    exact ⟨_,rotate (c25_13 s) e33_13 (by decide) (k _ _ z) rfl (by decide)⟩

def answer := if trimmed x then reread (s.P x) (control s) a else (s.P x).P a

theorem complete : ∑ a, (answer s x a)ᴴ * answer s x a = 1 := by
  cases e : trimmed x
  · simp only [answer,e,Bool.false_eq_true,if_false,(s.P x).ok.adj,(s.P x).ok.idem,
      (s.P x).ok.total]
  · simpa only [answer,e,if_true] using total (s.P x) (control s)

theorem negative (P : Obs d) : part P 1 false = P.P 0 + P.P 2 := by
  unfold part Obs.pick Obs.eval
  rw [Fin.sum_univ_four]
  change (1:ℂ) • P.P 0 + (0:ℂ) • P.P 1 + (1:ℂ) • P.P 2 + (0:ℂ) • P.P 3 = _
  simp

theorem cost (p : Safe s) (h : y ∈ table.choices x) (z : table.check x y a b = false) :
    size (answer s x a*T*(s.Q y).P b) ≤ 5411*ε := by
  unfold answer
  split
  · rename_i t
    cases v : sign a 1
    · cases r : spare x y
      · obtain ⟨g,f⟩ := retained x y a b t h r v z
        have u := p _ _ h _ _ g (.inl r)
        have w := p _ _ h _ _ f (.inl r)
        have m : Square.Close (2*ε) (part (s.P x) 1 false*T*(s.Q y).P b) 0 := by
          rw [Square.Close,sub_zero,negative,Matrix.add_mul,Matrix.add_mul]
          exact (rectHSNorm_add_le _ _ _).trans (by linarith only [u,w])
        have q := (m.left (control s)).lproj (part_proj (s.P x) 0 (sign a 0))
        rw [Square.Close,Matrix.mul_zero,Matrix.mul_zero,sub_zero] at q
        rw [reread,v,if_neg (by decide)]
        simp only [Matrix.mul_assoc] at q ⊢
        exact q.trans (by linarith only [s.pos])
      · obtain ⟨V,u⟩ := transfer s x y a b r z
        have i := (inactive _ _ a v (alert s x t)).rproj ((s.Q y).proj b)
        have j := u.lproj ((s.P x).proj (flip a))
        rw [Matrix.mul_assoc ((s.P x).P (flip a)), Matrix.mul_assoc (control s).val T] at i
        rw [← Matrix.mul_assoc _ (T*(s.Q y).P (opposite y b)),← Matrix.mul_assoc ((s.P x).P (flip a)) T] at j
        have L := (i.trans j).bound
        have w := p _ _ h _ _ (exchange x y a b r z) (.inr (by rw [flip1,v]; rfl))
        simp only [size,rectHSNorm_mul_unitary] at L w ⊢
        exact L.trans (by linarith only [w])
    · rw [active _ _ _ v]
      exact (p x y h a b z (.inr v)).trans (by linarith only [s.pos])
  · rename_i t
    have r : spare x y = false := by
      have l : ∀ x y, trimmed x ≠ true → spare x y = false := by decide
      exact l x y t
    exact (p x y h a b z (.inl r)).trans (by linarith only [s.pos])

#print axioms transfer
#print axioms cost
end
end MIPStar.Connes.Phase3Small.Birch
