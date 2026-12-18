module

public import Connes.ClipRead

@[expose] public section
/-! CLIP §3. Forbidden comparisons of a reconstructed question are
small, including comparisons against a selector. -/
namespace MIPStar.Connes.Clip

open Matrix Square Trit ThomGame.Analysis
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ : ℝ} {P : Obs d} {H : Obs k}
  {D : Request w} {Q : Bits w k}

theorem left_null (P : Obs d) :
    face P 2*active P = 0 := by
  change (1-active P)*active P = _
  rw [sub_mul,one_mul,(active_proj P).isIdempotentElem.eq,sub_self]

theorem left_live (P : Obs d) {a : J} (h : a ≠ 2) :
    face P a*(1-active P) = 0 := by
  rw [mul_sub,mul_one]
  fin_cases a
  · change face P 0-face P 0*active P = 0
    rw [keep_first,sub_self]
  · change P.P 1-P.P 1*(P.P 0+P.P 1) = _
    rw [mul_add,P.ok.orth 1 0 (by decide),P.ok.idem,zero_add,sub_self]
  · contradiction

theorem inactive {p b : K} {a : J}
    (h : Square.Close δ (active P*T) (T*reply H p))
    (e : primary p a b = false) : size (face P a*T*reply H b) ≤ δ := by
  have t : a = 2 ∧ b = p ∨ a ≠ 2 ∧ b = opp p :=
    (show ∀ a b p, primary p a b = false → a = 2 ∧ b = p ∨ a ≠ 2 ∧ b = opp p
      by decide) _ _ _ e
  rcases t with ⟨rfl,rfl⟩ | ⟨t,rfl⟩
  · have j := h.lproj (face_proj P 2)
    rw [← Matrix.mul_assoc,left_null,Matrix.zero_mul,← Matrix.mul_assoc] at j
    exact Wire.of_zero j.symm
  · have j := (compl h).lproj (face_proj P a)
    rw [← Matrix.mul_assoc,left_live _ t,Matrix.zero_mul,← Matrix.mul_assoc] at j
    rw [reply,pick_other]
    exact Wire.of_zero j.symm

theorem cond_bad {p b : K} {a : J} {A : M k}
    (h : Meet T P A (reply H p) δ) (e : secondary p a b = false) :
    size (face P a*T*reply H b) ≤ δ := by
  have t : a = 0 ∧ b = opp p ∨ a = 1 ∧ b = p :=
    (show ∀ a b p, secondary p a b = false → a = 0 ∧ b = opp p ∨ a = 1 ∧ b = p
      by decide) _ _ _ e
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [reply,pick_other]
    exact h.on
  · exact h.off

theorem Plays.bad (h : Plays T Q P D δ) (n : 0 ≤ δ) {y : Fin w} {a : J} {b : K}
    (e : forbids D y a b = true) : size (face P a*T*reply (Q y) b) ≤ 3*δ := by
  simp only [forbids,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.any_eq_true] at e
  rcases e with ⟨rfl,e⟩ | ⟨t,g,rfl,e⟩
  · exact inactive h.key e
  · exact (cond_bad (h.tests t g) e).trans (by linarith)

theorem Plays.mono {ε : ℝ} (h : Plays T Q P D δ) (e : δ ≤ ε) : Plays T Q P D ε := by
  have f := h.key.mono (show 3*δ ≤ 3*ε by linarith)
  exact ⟨f,fun t g => ⟨f,(h.tests t g).on.trans e,(h.tests t g).off.trans e⟩⟩

#print axioms Plays.bad

end
end MIPStar.Connes.Clip
