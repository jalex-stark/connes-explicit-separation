import Connes.GapFormal.OldControl

/-! Dinur/paper/hybrid.tex. For the five consistency tests, derive
equal tags from the old fine mirror and the actual square support. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur BridgePath BridgeHybrid Affine
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

variable {m K n : ℕ} [NeZero K] {Z O U V D C : Type} [Fintype O] [DecidableEq C]
    (W : Family (m+m) K n) (S : Synchronous Z O)
    (l r : Bits m → Z) (f : Bits m → O → U) (g : Bits m → O → V) (P : Reader D U V)
    (F : Bits m → Bits m → U → C) (G : Bits m → Bits m → V → C)
    {a b : Pair (m+m) × O}

omit [DecidableEq C] in
/-- The two old-answer tags agree at the first diagonal cell (sec:usesquare). -/
theorem tag11 (h : Overlap W (extra m) r1 c1 a.1 b.1)
    (ho : S.corr (askL l r (K:=K) r1 a.1) (askR l r c1 b.1) a.2 b.2 ≠ 0) :
    (hybridBoard P F G).row1 (sendL f g P (K:=K) r1 a) =
      (hybridBoard P F G).col1 (sendR f g P c1 b) := by
  have he := share11 W h
  have eq := congrArg (fun s => (halves m s).1) he
  have hr := same_read S l f (a:=a.2) (b:=b.2) ho eq
  simp only [hybridBoard,sendL,sendR,P.readL,Prod.mk.injEq]
  exact ⟨he,hr⟩

omit [DecidableEq C] in
/-- The two old-answer tags agree at the second diagonal cell (sec:usesquare). -/
theorem tag22 (h : Overlap W (extra m) r2 c2 a.1 b.1)
    (ho : S.corr (askL l r (K:=K) r2 a.1) (askR l r c2 b.1) a.2 b.2 ≠ 0) :
    (hybridBoard P F G).row2 (sendL f g P (K:=K) r2 a) =
      (hybridBoard P F G).col2 (sendR f g P c2 b) := by
  have he := share22 W h
  have eq := congrArg (fun s => (halves m s).2) he
  have hr := same_read S r g (a:=a.2) (b:=b.2) ho eq
  simp only [hybridBoard,sendL,sendR,P.readR,Prod.mk.injEq]
  exact ⟨he,hr⟩

/-- The hybrid row agrees with the first column's copy of the old tag (sec:usesquare). -/
theorem tag41 (h : Overlap W (extra m) (r4 ()) c1 a.1 b.1)
    (ho : S.corr (askL l r (K:=K) (r4 ()) a.1) (askR l r c1 b.1) a.2 b.2 ≠ 0) :
    (hybridBoard P F G).hybrid.l4 (sendL f g P (K:=K) (r4 ()) a) =
      (hybridBoard P F G).hybrid.copy1 (sendR f g P c1 b) := by
  have he := share41 W h
  have hr := same_read S l f (a:=a.2) (b:=b.2) ho he
  simp only [Closed.hybrid,hybridBoard,sendL,sendR,P.readL,Prod.mk.injEq]
  exact ⟨he,hr⟩

/-- The hybrid column agrees with the second row's copy of the old tag (sec:usesquare). -/
theorem tag24 (h : Overlap W (extra m) r2 (c4 ()) a.1 b.1)
    (ho : S.corr (askL l r (K:=K) r2 a.1) (askR l r (c4 ()) b.1) a.2 b.2 ≠ 0) :
    (hybridBoard P F G).hybrid.copy2 (sendL f g P (K:=K) r2 a) =
      (hybridBoard P F G).hybrid.r4 (sendR f g P (c4 ()) b) := by
  have he := share24 W h
  have hr := same_read S r g (a:=a.2) (b:=b.2) ho he
  simp only [Closed.hybrid,hybridBoard,sendL,sendR,P.readR,Prod.mk.injEq]
  exact ⟨he,hr⟩

omit [DecidableEq C] in
/-- At 44 the two old inputs come from the same hybrid outcome (sec:usesquare). -/
theorem tag44 (win : ∀ x y i j, S.corr (l x) (r y) i j ≠ 0 → F x y (f x i) = G x y (g y j))
    (h : Overlap W (extra m) (r4 ()) (c4 ()) a.1 b.1)
    (ho : S.corr (askL l r (K:=K) (r4 ()) a.1) (askR l r (c4 ()) b.1) a.2 b.2 ≠ 0) :
    (hybridBoard P F G).left44 (sendL f g P (K:=K) (r4 ()) a) =
      (hybridBoard P F G).right44 (sendR f g P (c4 ()) b) := by
  have he := share44 W h
  have hr := win (halves m a.1.1).1 (halves m b.1.1).2 a.2 b.2 ho
  rw [he] at hr
  simp only [Closed.left44,Closed.right44,hybridBoard,sendL,sendR,P.readL,P.readR,he,hr]

#print axioms tag11
#print axioms tag22
#print axioms tag41
#print axioms tag24
#print axioms tag44
end MIPStar.GapFormal.Square
