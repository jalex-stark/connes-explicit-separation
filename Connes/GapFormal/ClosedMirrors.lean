import Connes.GapFormal.SquarePlay

/-! Dinur/paper/hybrid.tex. A hybrid prompt reads Z on the first half
and X on the second half of the first register (sec:usesquare). -/
noncomputable section
namespace MIPStar.GapFormal.Square

section
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix

section
set_option maxHeartbeats 1000000

variable {m : ℕ}

/-- Keep one of the two disjoint coordinate sets. -/
def cut (m : ℕ) (b : Bool) : Bits (m+m) →+ Bits (m+m) where
  toFun x i := if decide (i.val < m) = b then x i else 0
  map_zero' := by ext; simp
  map_add' x y := by ext i; simp; split_ifs <;> simp

/-- A coordinate mask survives precisely on its selected half. -/
lemma cut_point (i : Fin (m+m)) (b : Bool) :
    cut m b (Pi.single i 1) = if decide (i.val < m) = b then Pi.single i 1 else 0 := by
  funext j
  by_cases he : j = i
  · subst j
    simp only [cut,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    split_ifs <;> rfl
  · split_ifs <;> simp [cut,Pi.single_eq_of_ne he]

/-- Masks supported on opposite halves pair trivially. -/
lemma cut_disjoint (x y : Bits (m+m)) : (dot (m+m)).bit (cut m true x) (cut m false y) =
    false := by
  have h : cut m true x ⬝ᵥ cut m false y = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val < m <;> simp [cut,hi]
  change bit (_ ⬝ᵥ _) = _
  rw [h]; rfl

/-- The entire hybrid register fits in one string. The other entry is constant and may be ignored. -/
def hybrid (m : ℕ) : Prompt (m+m) (Pair (m+m)) :=
  prompt ((oneReg _).comp (cut m true)) ((oneReg _).comp (cut m false)) 0 0
    (by
      intro u v
      change ((dot _).bit (cut m true u) (cut m false v) ^^ (dot _).bit 0 0) = _
      rw [cut_disjoint,(dot _).zero_left]; rfl)
    (fun _ _ => (pairing _).zero_left _)
    (fun _ _ => ((pairing _).zero_left _).trans ((pairing _).zero_right _).symm)

/-- On the first half the hybrid agrees with the first action of the first column. -/
lemma hybrid_first (i : Fin m) :
    (hybrid m).a.M (Pi.single (Fin.castAdd m i) 1) =
      (west (m+m)).a.M (Pi.single (Fin.castAdd m i) 1) := by
  let z : Bits (m+m) := Pi.single (Fin.castAdd m i) 1
  change weyl (cut m true z,0) (cut m false z,0) = weyl (z,0) 0
  have hi : (Fin.castAdd m i).val < m := i.isLt
  simp only [z,cut_point,decide_eq_true hi,if_true,Bool.true_eq_false,if_false]
  rfl

/-- On the last half the hybrid agrees with the second action of the middle row. -/
lemma hybrid_last (i : Fin m) :
    (hybrid m).a.M (Pi.single (Fin.natAdd m i) 1) =
      (middle (m+m)).b.M (Pi.single (Fin.natAdd m i) 1) := by
  let z : Bits (m+m) := Pi.single (Fin.natAdd m i) 1
  change weyl (cut m true z,0) (cut m false z,0) = weyl 0 (z,0)
  have hi : ¬(Fin.natAdd m i).val < m := Nat.not_lt.mpr (Nat.le_add_right _ _)
  simp only [z,cut_point,decide_eq_false hi,if_true,Bool.false_eq_true,if_false]
  rfl

end

/-! Dinur/paper/hybrid.tex. Overlap on the hybrid edges forces equality
of precisely the portions of the old questions needed by their controls (sec:usesquare). -/
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {m K n : ℕ} [NeZero K] (W : Family (m+m) K n)
    {a b : Pair (m+m)}

/-- Use the hybrid as the unique auxiliary measurement. -/
abbrev extra (m : ℕ) (_ : Unit) := hybrid m

/-- The designated first half is shared by row 4 and column 1. -/
theorem share41 (h : Overlap W (extra m) (r4 ()) c1 a b) :
    (halves m a.1).1 = (halves m b.1).1 := by
  funext i
  let v : Bits (m+m) := Pi.single (Fin.castAdd m i) 1
  have hl := (hybrid m).fst v a
  rw [hybrid_first i] at hl
  have he := same_sign (P:=(hybrid m).measure) (Q:=(west _).measure) (a:=a) (b:=b)
    h ((west _).a.star v) hl ((west _).fst v b)
  apply bit_inj
  simpa only [dot,v,single_one_dotProduct] using he

/-- The designated last half is shared by row 2 and column 4. -/
theorem share24 (h : Overlap W (extra m) r2 (c4 ()) a b) :
    (halves m a.2).2 = (halves m b.1).2 := by
  funext i
  let v : Bits (m+m) := Pi.single (Fin.natAdd m i) 1
  have hr := (hybrid m).fst v b
  rw [hybrid_last i] at hr
  have he := same_sign (P:=(middle _).measure) (Q:=(hybrid m).measure) (a:=a) (b:=b)
    h ((middle _).b.star v) ((middle _).snd v a) hr
  apply bit_inj
  simpa only [dot,v,single_one_dotProduct] using he

/-- Both sides have the identical hybrid measurement at 44. -/
theorem share44 (h : Overlap W (extra m) (r4 ()) (c4 ()) a b) : a = b := by
  by_contra hn
  exact h (proj_orthogonal (hybrid m).measure a b hn)

/-- Equality of every linear bit reading determines the word. -/
lemma read_equal {w : ℕ} {a b : Bits w}
    (h : (fun v => (dot w).bit v a) = fun v => (dot w).bit v b) : a = b := by
  apply dot_inj w
  funext v
  rw [dot_symm w a,dot_symm w b]
  exact congrFun h v

/-- The first ordinary cell shares its entire first register. -/
theorem share11 (h : Overlap W (extra m) r1 c1 a b) : a.1 = b.1 :=
  read_equal (views W (extra m) h)

/-- The second diagonal cell shares its entire second register. -/
theorem share22 (h : Overlap W (extra m) r2 c2 a b) : a.2 = b.2 :=
  read_equal (views W (extra m) h)

end

end

/-! Dinur/paper/hybrid.tex. For a closed square the extra answer is
controlled by one old question, with mirrors on both sides (sec:usesquare). -/
section
open MIPStar.Connes.Dinur BridgePath Affine
open scoped Classical
set_option maxHeartbeats 1000000

/-- Row alphabet of the closed trial including one hybrid row. -/
abbrev Left (K : ℕ) := Row Unit (Labels K)
/-- Column alphabet of the closed trial including one hybrid column. -/
abbrev Right := Col Unit

variable {m K : ℕ} {Z O U V D : Type} [Fintype O] (S : Synchronous Z O)
    (l r : Bits m → Z) (f : Bits m → O → U) (g : Bits m → O → V) (P : Reader D U V)

/-- The two branches are respectively controlled by a Z and an X half. -/
def askL (l r : Bits m → Z) (x : Left K) (s : Pair (m+m)) : Z :=
  match x with
  | .inl (.inl true) => r (halves m s.2).2
  | _ => l (halves m s.1).1

/-- On column 4 the second half is read from the hybrid string itself. -/
def askR (l r : Bits m → Z) (y : Right) (s : Pair (m+m)) : Z :=
  match y with
  | .inr true => r (halves m s.2).2
  | .inl (.inr _) => r (halves m s.1).2
  | _ => l (halves m s.1).1

/-- Construct Alice's closed answer from the two registers and the chosen old reply. -/
def sendL (x : Left K) (a : Pair (m+m) × O) : ClosedOut m D :=
  (a.1, match x with
    | .inl (.inl true) => P.sendR (g (halves m a.1.2).2 a.2)
    | _ => P.sendL (f (halves m a.1.1).1 a.2))

/-- Construct Bob's closed answer from the two registers and the chosen old reply. -/
def sendR (y : Right) (a : Pair (m+m) × O) : ClosedOut m D :=
  (a.1, match y with
    | .inr true => P.sendR (g (halves m a.1.2).2 a.2)
    | .inl (.inr _) => P.sendR (g (halves m a.1.1).2 a.2)
    | _ => P.sendL (f (halves m a.1.1).1 a.2))

/-- On the four consistency edges both the selected string and the decoded old answer coincide. -/
theorem same_read {A : Type} (q : Bits m → Z) (u : Bits m → O → A) {x y : Bits m}
    {a b : O} (h : S.corr (q x) (q y) a b ≠ 0) (he : x = y) :
    u x a = u y b := by
  subst y
  rw [S.agree _ _ _ h]

end

/-! Dinur/paper/hybrid.tex. For the five consistency tests, derive
equal tags from the old fine mirror and the actual square support (sec:usesquare). -/
section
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
/-- The two old-answer tags agree at the first diagonal cell. -/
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
/-- The two old-answer tags agree at the second diagonal cell. -/
theorem tag22 (h : Overlap W (extra m) r2 c2 a.1 b.1)
    (ho : S.corr (askL l r (K:=K) r2 a.1) (askR l r c2 b.1) a.2 b.2 ≠ 0) :
    (hybridBoard P F G).row2 (sendL f g P (K:=K) r2 a) =
      (hybridBoard P F G).col2 (sendR f g P c2 b) := by
  have he := share22 W h
  have eq := congrArg (fun s => (halves m s).2) he
  have hr := same_read S r g (a:=a.2) (b:=b.2) ho eq
  simp only [hybridBoard,sendL,sendR,P.readR,Prod.mk.injEq]
  exact ⟨he,hr⟩

/-- The hybrid row agrees with the first column's copy of the old tag. -/
theorem tag41 (h : Overlap W (extra m) (r4 ()) c1 a.1 b.1)
    (ho : S.corr (askL l r (K:=K) (r4 ()) a.1) (askR l r c1 b.1) a.2 b.2 ≠ 0) :
    (hybridBoard P F G).hybrid.l4 (sendL f g P (K:=K) (r4 ()) a) =
      (hybridBoard P F G).hybrid.copy1 (sendR f g P c1 b) := by
  have he := share41 W h
  have hr := same_read S l f (a:=a.2) (b:=b.2) ho he
  simp only [Closed.hybrid,hybridBoard,sendL,sendR,P.readL,Prod.mk.injEq]
  exact ⟨he,hr⟩

/-- The hybrid column agrees with the second row's copy of the old tag. -/
theorem tag24 (h : Overlap W (extra m) r2 (c4 ()) a.1 b.1)
    (ho : S.corr (askL l r (K:=K) r2 a.1) (askR l r (c4 ()) b.1) a.2 b.2 ≠ 0) :
    (hybridBoard P F G).hybrid.copy2 (sendL f g P (K:=K) r2 a) =
      (hybridBoard P F G).hybrid.r4 (sendR f g P (c4 ()) b) := by
  have he := share24 W h
  have hr := same_read S r g (a:=a.2) (b:=b.2) ho he
  simp only [Closed.hybrid,hybridBoard,sendL,sendR,P.readR,Prod.mk.injEq]
  exact ⟨he,hr⟩

omit [DecidableEq C] in
/-- At 44 the two old inputs come from the same hybrid outcome. -/
theorem tag44 (win : ∀ x y i j, S.corr (l x) (r y) i j ≠ 0 → F x y (f x i) = G x y (g y j))
    (h : Overlap W (extra m) (r4 ()) (c4 ()) a.1 b.1)
    (ho : S.corr (askL l r (K:=K) (r4 ()) a.1) (askR l r (c4 ()) b.1) a.2 b.2 ≠ 0) :
    (hybridBoard P F G).left44 (sendL f g P (K:=K) (r4 ()) a) =
      (hybridBoard P F G).right44 (sendR f g P (c4 ()) b) := by
  have he := share44 W h
  have hr := win (halves m a.1.1).1 (halves m b.1.1).2 a.2 b.2 ho
  rw [he] at hr
  simp only [Closed.left44,Closed.right44,hybridBoard,sendL,sendR,P.readL,P.readR,he,hr]

end

/-! Dinur/paper/hybrid.tex. Every old mirrored resource yields a new
fine mirrored resource on the four-role trial. -/
section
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

end

end MIPStar.GapFormal.Square
