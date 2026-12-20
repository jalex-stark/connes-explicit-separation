import Connes.GapFormal.SharedAnswers

/-! Dinur/paper/hybrid.tex. Every old mirrored resource yields a new
fine mirrored resource on the four-role trial. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur BridgePath Affine
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

variable {m K n : ℕ} [NeZero K] {Z O U V D C : Type} [Fintype O] [DecidableEq C]
    (W : Family (m+m) K n) (S : Synchronous Z O)
    (l r : Bits m → Z) (f : Bits m → O → U) (g : Bits m → O → V) (P : Reader D U V)
    (F : Bits m → Bits m → U → C) (G : Bits m → Bits m → V → C)

/-- The local readouts have equal tags on every supported pair (sec:usesquare). -/
private lemma tag_pass
    (win : ∀ x y i j, S.corr (l x) (r y) i j ≠ 0 → F x y (f x i) = G x y (g y j))
    (x : Left K) (y : Right) (a b : Pair (m+m) × O) (h : Overlap W (extra m) x y a.1 b.1)
    (ho : S.corr (askL l r x a.1) (askR l r y b.1) a.2 b.2 ≠ 0) :
    (hybridTrial P F G).left x y (sendL f g P x a) =
      (hybridTrial P F G).right x y (sendR f g P y b) := by
  rcases x with ((i|⟨⟩)|z)
  · cases i <;> rcases y with ((⟨⟩|⟨⟩)|j)
    · rfl
    · rfl
    · cases j
      · exact congrArg (fun s => show HybridTag m U V C from some (Sum.inl s))
          (tag11 W S l r f g P F G h ho)
      · rfl
    · rfl
    · exact congrArg (fun s => show HybridTag m U V C from some (Sum.inr (.inr (.inr (.inl s)))))
        (tag24 W S l r f g P F G h ho)
    · cases j
      · rfl
      · exact congrArg (fun s => show HybridTag m U V C from some (Sum.inr (.inl s)))
          (tag22 W S l r f g P F G h ho)
  · rcases y with ((⟨⟩|⟨⟩)|j)
    · rfl
    · exact congrArg (fun s => show HybridTag m U V C from some (Sum.inr (.inr (.inr (.inr s)))))
        (tag44 W S l r f g P F G win h ho)
    · cases j
      · exact congrArg (fun s => show HybridTag m U V C from some (Sum.inr (.inr (.inl s))))
          (tag41 W S l r f g P F G h ho)
      · rfl
  · rfl

/-- The complete comparison test, including the hybrid corner and all character equalities, holds
on the support of one commuting strategy (sec:usesquare). -/
theorem closed_mirrors [DecidableEq ((Bits (m+m) → Bool) × HybridTag m U V C)]
    (old : Bits m → Bits m → U → V → Bool)
    (cmp : ∀ x y u v, old x y u v = true ↔ F x y u = G x y v)
    (hm : Mirrors old) : Mirrors (cell (closedTrial P F G W)) := by
  obtain ⟨Z',O',_,T,ll,rr,ff,gg,hwin⟩ := hm
  let q := Sum.elim (askL (K:=K) ll rr) (askR ll rr)
  let R := (resource W (extra m)).control T id q
  refine ⟨_,_,_,R,Sum.inl,Sum.inr,sendL ff gg P,sendR ff gg P,?_⟩
  intro x y a b h
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  have hov := support W (extra m) (x:=x) (y:=y) (a:=a.1) (b:=b.1) ha
  have he := tag_pass W T ll rr ff gg P F G
    (fun x y i j he => (cmp _ _ _ _).mp (hwin x y i j he)) x y a b hov hb
  simp only [cell,decide_eq_true_eq]
  exact ⟨Prod.ext (views W (extra m) hov) he,rfl⟩

#print axioms closed_mirrors
end MIPStar.GapFormal.Square
