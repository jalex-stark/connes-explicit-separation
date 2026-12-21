import Connes.LowerBd.FiveWords
import Connes.LowerBd.FiveCert0
import Connes.LowerBd.FiveCert1
import Connes.LowerBd.FiveCert

/-!
# Soundness of the compact five-question certificate
-/

namespace MIPStar.LowerBd.Five
open Kernel
noncomputable section

def toJ : Sym → J
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3 | .s4 => 4

def toWord (w : SWord) : Word := w.map toJ

private theorem int_add (a b : ℤ) : Int.add a b = a + b := rfl
private theorem int_mul (a b : ℤ) : Int.mul a b = a * b := rfl
private theorem int_neg (a : ℤ) : Int.neg a = -a := rfl

private theorem toJ_inj {a b : Sym} (h : toJ a = toJ b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem toJ_eq0 {a : Sym} : toJ a = 0 ↔ a = .s0 := by cases a <;> decide
private theorem beq_iff (a b : Sym) : a.beq b = true ↔ a = b := by cases a <;> cases b <;> decide
private theorem sw0_eq (b x : Sym) : toJ (Sym.sw0 b x) = Equiv.swap 0 (toJ b) (toJ x) := by
  cases b <;> cases x <;> decide

private theorem mapSw0_eq (b : Sym) (w : SWord) :
    toWord (mapSw0 b w) = (toWord w).map (Equiv.swap 0 (toJ b)) := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [mapSw0, toWord, List.map_cons, sw0_eq]; exact congrArg _ ih

private theorem revApp_eq (u v : SWord) : revApp u v = u.reverse ++ v := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih => simp [revApp, ih]

private theorem seam_len (u v : SWord) : (seam u v).length ≤ u.length + v.length := by
  induction u generalizing v with
  | nil => simp [seam, revApp_eq]
  | cons a u ih =>
    cases v with
    | nil => simp [seam, revApp_eq]
    | cons b v =>
      simp only [seam]; split
      · exact (ih v).trans (by simp; omega)
      · simp [revApp_eq]; omega

private theorem ren1_ne {a b c x : Sym} (hx : x ≠ .s0) (w : SWord) :
    ren1 a b c (x :: w) =
      if x.beq a then .s1 :: ren1 a b c w
      else if a.beq .s0 then .s1 :: ren1 x b c w
      else if x.beq b then .s2 :: ren1 a b c w
      else if b.beq .s0 then .s2 :: ren1 a x c w
      else if x.beq c then .s3 :: ren1 a b c w
      else if c.beq .s0 then .s3 :: ren1 a b x w
      else .s4 :: ren1 a b c w := by
  cases x <;> first | exact (hx rfl).elim | rfl

private theorem ren1_len (a b c : Sym) (w : SWord) : (ren1 a b c w).length = w.length := by
  induction w generalizing a b c with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = .s0
    · subst hx; simp [ren1, ih]
    · rw [ren1_ne hx]; split_ifs <;> simp [ih]

private theorem orient_len (w : SWord) : (orient w).length = w.length := by
  unfold orient; dsimp only
  split <;> try split
  all_goals simp [ren1_len, revApp_eq]

private theorem strip_len (w : SWord) (c : ℤ) : (strip w c).1.length ≤ w.length := by
  cases w with
  | nil => exact le_rfl
  | cons a w => cases a <;> simp [strip, revApp_eq]

private theorem Law.seam_eq {m : Word → ℝ} (h : Law m) (u v : SWord) :
    m (toWord (seam u v)) = m ((toWord u).reverse ++ toWord v) := by
  induction u generalizing v with
  | nil => simp [seam, revApp_eq, toWord]
  | cons a u ih =>
    cases v with
    | nil => simp [seam, revApp_eq, toWord]
    | cons b v =>
      simp only [seam]
      by_cases hab : a.beq b
      · rw [if_pos hab, ih v]; obtain rfl := (beq_iff a b).mp hab
        simpa [toWord, List.append_assoc] using (h.erase (toJ a) (toWord u).reverse (toWord v)).symm
      · rw [if_neg hab, revApp_eq]; simp [toWord, List.append_assoc]

private def mkPerm (a b c : Sym) : Equiv.Perm J :=
  let p1 : Equiv.Perm J := if a = .s0 then 1 else Equiv.swap 1 (toJ a)
  let p2 : Equiv.Perm J := if b = .s0 then p1 else Equiv.swap 2 (p1 (toJ b)) * p1
  if c = .s0 then p2 else Equiv.swap 3 (p2 (toJ c)) * p2

private theorem mkPerm_spec (a b c : Sym)
    (hab : a = .s0 → b = .s0) (hbc : b = .s0 → c = .s0)
    (h1 : a ≠ .s0 → b ≠ a) (h2 : a ≠ .s0 → c ≠ a) (h3 : b ≠ .s0 → c ≠ b) :
    mkPerm a b c 0 = 0 ∧ (a ≠ .s0 → mkPerm a b c (toJ a) = 1) ∧
    (b ≠ .s0 → mkPerm a b c (toJ b) = 2) ∧ (c ≠ .s0 → mkPerm a b c (toJ c) = 3) := by
  unfold mkPerm; dsimp only
  let p1 : Equiv.Perm J := if a = .s0 then 1 else Equiv.swap 1 (toJ a)
  let p2 : Equiv.Perm J := if b = .s0 then p1 else Equiv.swap 2 (p1 (toJ b)) * p1
  have hp10 : p1 0 = 0 := by
    by_cases ha : a = .s0
    · simp [p1, ha]
    · simp only [p1, if_neg ha]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm (mt toJ_eq0.mp ha))
  have hp1a (ha : a ≠ .s0) : p1 (toJ a) = 1 := by simp [p1, ha]
  have hp20 : p2 0 = 0 := by
    by_cases hb : b = .s0
    · simp [p2, hb, hp10]
    · simp only [p2, if_neg hb, Equiv.Perm.mul_apply, hp10]
      exact Equiv.swap_apply_of_ne_of_ne (by decide)
        (fun e => hb (toJ_eq0.mp (p1.injective (hp10.trans e)).symm))
  have hp2a (ha : a ≠ .s0) : p2 (toJ a) = 1 := by
    by_cases hb : b = .s0
    · simp [p2, hb, hp1a ha]
    · simp only [p2, if_neg hb, Equiv.Perm.mul_apply, hp1a ha]
      exact Equiv.swap_apply_of_ne_of_ne (by decide)
        (fun e => h1 ha (toJ_inj (p1.injective ((hp1a ha).trans e)).symm))
  have hp2b (hb : b ≠ .s0) : p2 (toJ b) = 2 := by simp [p2, hb]
  by_cases hc : c = .s0
  · simp only [if_pos hc]
    exact ⟨hp20, hp2a, hp2b, fun h => (h hc).elim⟩
  · simp only [if_neg hc, Equiv.Perm.mul_apply]
    have hb : b ≠ .s0 := mt hbc hc
    have ha : a ≠ .s0 := mt hab hb
    refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ => Equiv.swap_apply_right _ _⟩
    · rw [hp20]; exact Equiv.swap_apply_of_ne_of_ne (by decide)
        (fun e => hc (toJ_eq0.mp (p2.injective (hp20.trans e)).symm))
    · rw [hp2a ha]; exact Equiv.swap_apply_of_ne_of_ne (by decide)
        (fun e => h2 ha (toJ_inj (p2.injective ((hp2a ha).trans e)).symm))
    · rw [hp2b hb]; exact Equiv.swap_apply_of_ne_of_ne (by decide)
        (fun e => h3 hb (toJ_inj (p2.injective ((hp2b hb).trans e)).symm))

private theorem ren1_perm (a b c : Sym)
    (hab : a = .s0 → b = .s0) (hbc : b = .s0 → c = .s0)
    (h1 : a ≠ .s0 → b ≠ a) (h2 : a ≠ .s0 → c ≠ a) (h3 : b ≠ .s0 → c ≠ b)
    (w : SWord) :
    ∃ π : Equiv.Perm J, π 0 = 0 ∧
      (a ≠ .s0 → π (toJ a) = 1) ∧ (b ≠ .s0 → π (toJ b) = 2) ∧ (c ≠ .s0 → π (toJ c) = 3) ∧
      toWord (ren1 a b c w) = (toWord w).map π := by
  induction w generalizing a b c with
  | nil =>
    obtain ⟨p0, p1, p2, p3⟩ := mkPerm_spec a b c hab hbc h1 h2 h3
    exact ⟨mkPerm a b c, p0, p1, p2, p3, rfl⟩
  | cons x w ih =>
    by_cases hx0 : x = .s0
    · subst hx0
      obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih a b c hab hbc h1 h2 h3
      exact ⟨π, h0, ha, hb, hc, by simp only [ren1, toWord, List.map_cons, toJ, h0]; exact congrArg _ hw⟩
    · rw [ren1_ne hx0]
      split_ifs with hxa ha0 hxb hb0 hxc hc0
      · obtain rfl := (beq_iff x a).mp hxa
        obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih x b c hab hbc h1 h2 h3
        exact ⟨π, h0, ha, hb, hc, by simp only [toWord, List.map_cons, ha hx0]; exact congrArg (1 :: ·) hw⟩
      · obtain rfl := (beq_iff a .s0).mp ha0
        have hb0 := hab rfl; subst hb0; have hc0 := hbc rfl; subst hc0
        obtain ⟨π, h0, hx1, _, _, hw⟩ :=
          ih x .s0 .s0 (fun h => (hx0 h).elim) (fun _ => rfl)
            (fun _ => Ne.symm hx0) (fun _ => Ne.symm hx0) (fun h => (h rfl).elim)
        exact ⟨π, h0, fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h rfl).elim,
          by simp only [toWord, List.map_cons, hx1 hx0]; exact congrArg (1 :: ·) hw⟩
      · obtain rfl := (beq_iff x b).mp hxb
        obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih a x c hab hbc h1 h2 h3
        exact ⟨π, h0, ha, hb, hc, by simp only [toWord, List.map_cons, hb hx0]; exact congrArg (2 :: ·) hw⟩
      · obtain rfl := (beq_iff b .s0).mp hb0
        have hc0 := hbc rfl; subst hc0
        have ha0' : a ≠ .s0 := fun e => ha0 ((beq_iff a .s0).mpr e)
        have hxa' : x ≠ a := fun e => hxa ((beq_iff x a).mpr e)
        obtain ⟨π, h0, ha, hx2, _, hw⟩ :=
          ih a x .s0 (fun h => (ha0' h).elim) (fun h => (hx0 h).elim) (fun _ => hxa')
            (fun _ e => ha0' e.symm) (fun _ => Ne.symm hx0)
        exact ⟨π, h0, ha, fun h => (h rfl).elim, fun h => (h rfl).elim,
          by simp only [toWord, List.map_cons, hx2 hx0]; exact congrArg (2 :: ·) hw⟩
      · obtain rfl := (beq_iff x c).mp hxc
        obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih a b x hab hbc h1 h2 h3
        exact ⟨π, h0, ha, hb, hc, by simp only [toWord, List.map_cons, hc hx0]; exact congrArg (3 :: ·) hw⟩
      · obtain rfl := (beq_iff c .s0).mp hc0
        have ha0' : a ≠ .s0 := fun e => ha0 ((beq_iff a .s0).mpr e)
        have hb0' : b ≠ .s0 := fun e => hb0 ((beq_iff b .s0).mpr e)
        have hxa' : x ≠ a := fun e => hxa ((beq_iff x a).mpr e)
        have hxb' : x ≠ b := fun e => hxb ((beq_iff x b).mpr e)
        obtain ⟨π, h0, ha, hb, hx3, hw⟩ :=
          ih a b x (fun h => (ha0' h).elim) (fun h => (hb0' h).elim) h1 (fun _ => hxa') (fun _ => hxb')
        exact ⟨π, h0, ha, hb, fun h => (h rfl).elim,
          by simp only [toWord, List.map_cons, hx3 hx0]; exact congrArg (3 :: ·) hw⟩
      · obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih a b c hab hbc h1 h2 h3
        have ha0' : a ≠ .s0 := fun e => ha0 ((beq_iff a .s0).mpr e)
        have hb0' : b ≠ .s0 := fun e => hb0 ((beq_iff b .s0).mpr e)
        have hc0' : c ≠ .s0 := fun e => hc0 ((beq_iff c .s0).mpr e)
        have hne (y : Sym) (hy : x ≠ y) (k : J) (hk : π (toJ y) = k) : (π (toJ x)).val ≠ k.val :=
          fun e => hy (toJ_inj (π.injective (Fin.ext (e.trans (congrArg Fin.val hk.symm)))))
        have h4 : π (toJ x) = 4 := Fin.ext (by
          have := (π (toJ x)).isLt
          have := hne .s0 hx0 0 h0
          have := hne a (fun e => hxa ((beq_iff x a).mpr e)) 1 (ha ha0')
          have := hne b (fun e => hxb ((beq_iff x b).mpr e)) 2 (hb hb0')
          have := hne c (fun e => hxc ((beq_iff x c).mpr e)) 3 (hc hc0')
          omega)
        exact ⟨π, h0, ha, hb, hc, by simp only [toWord, List.map_cons, h4]; exact congrArg (4 :: ·) hw⟩

private theorem Law.ren1_eq {m : Word → ℝ} (h : Law m) (w : SWord) :
    m (toWord (ren1 .s0 .s0 .s0 w)) = m (toWord w) := by
  obtain ⟨π, h0, _, _, _, hw⟩ :=
    ren1_perm .s0 .s0 .s0 (fun _ => rfl) (fun _ => rfl)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim) w
  rw [hw, h.symm π h0]

private theorem Law.orient_eq {m : Word → ℝ} (h : Law m) (w : SWord) :
    m (toWord (orient w)) = m (toWord w) := by
  have hr (u : SWord) : m (toWord (ren1 .s0 .s0 .s0 (revApp u []))) = m (toWord u) := by
    rw [h.ren1_eq, revApp_eq, List.append_nil]; simpa [toWord] using h.rev (toWord u)
  unfold orient; dsimp only
  split <;> try split
  all_goals first | exact h.ren1_eq _ | exact hr _

private theorem Law.strip_eq {m : Word → ℝ} (h : Law m) (w : SWord) (c : ℤ) :
    ((strip w c).2 : ℝ) * m (toWord (strip w c).1) = (c : ℝ) * m (toWord w) := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases a <;> simp only [strip, revApp_eq, List.append_nil, toWord, List.map_reverse,
      List.map_cons, toJ, int_neg]
    · rw [Int.cast_neg, h.rev, h.head]; ring
    all_goals rw [← List.reverse_cons, List.map_reverse, h.rev]; simp [toJ]

/-- Evaluate a prefix tree at a word functional on `SWord`. -/
def evalTable : Table → (SWord → ℝ) → ℝ
  | .empty, _ => 0
  | .node k a b c d e, f =>
    (k : ℝ) * f [] + evalTable a (fun w => f (.s0 :: w)) + evalTable b (fun w => f (.s1 :: w)) +
      evalTable c (fun w => f (.s2 :: w)) + evalTable d (fun w => f (.s3 :: w)) +
      evalTable e (fun w => f (.s4 :: w))

private theorem evalTable_mono (w : SWord) (k : ℤ) (f : SWord → ℝ) :
    evalTable (Table.mono w k) f = (k : ℝ) * f w := by
  induction w generalizing f with
  | nil => simp [Table.mono, evalTable]
  | cons s w ih => cases s <;> simp [Table.mono, evalTable, ih]

private theorem evalTable_plus (p q : Table) (f : SWord → ℝ) :
    evalTable (Table.plus p q) f = evalTable p f + evalTable q f := by
  induction p generalizing q f with
  | empty => simp [Table.plus, evalTable]
  | node k a b c d e ha hb hc hd he =>
    cases q with
    | empty => simp [Table.plus, evalTable]
    | node l p1 p2 p3 p4 p5 =>
      rw [Table.plus, evalTable, ha, hb, hc, hd, he, evalTable, evalTable, int_add, Int.cast_add]; ring

private theorem mergePairs_len (xs : List Table) :
    (Table.mergePairs xs).length ≤ (xs.length + 1) / 2 := by
  match xs with
  | [] | [_] => simp [Table.mergePairs]
  | _ :: _ :: rest => simp only [Table.mergePairs, List.length_cons]; have := mergePairs_len rest; omega

private theorem evalTable_mergePairs (xs : List Table) (f : SWord → ℝ) :
    ((Table.mergePairs xs).map fun t => evalTable t f).sum =
      (xs.map fun t => evalTable t f).sum := by
  match xs with
  | [] | [_] => rfl
  | x :: y :: rest =>
    simp only [Table.mergePairs, List.map_cons, List.sum_cons, evalTable_plus,
      evalTable_mergePairs rest, add_assoc]

private theorem evalTable_mergeAll (fuel : ℕ) (xs : List Table) (h : xs.length ≤ 2 ^ fuel)
    (f : SWord → ℝ) :
    evalTable (Table.mergeAll fuel xs) f = (xs.map fun t => evalTable t f).sum := by
  induction fuel generalizing xs with
  | zero => match xs with | [] => rfl | [x] => simp [Table.mergeAll] | _ :: _ :: _ => simp at h
  | succ fuel ih =>
    match xs with
    | [] => rfl
    | [x] => simp [Table.mergeAll]
    | x :: y :: rest =>
      have hm := mergePairs_len (x :: y :: rest)
      simp only [List.length_cons, pow_succ] at h hm
      simp only [Table.mergeAll]; rw [ih _ (by omega), evalTable_mergePairs]

private theorem evalTable_rawTerm {m : Word → ℝ} (h : Law m) (w : SWord) (k : ℤ) :
    evalTable (Table.rawTerm w k) (fun u => m (toWord u)) = (k : ℝ) * m (toWord w) := by
  unfold Table.rawTerm; dsimp only; rw [evalTable_mono, h.strip_eq, h.strip_eq]

private theorem evalTable_normTree {m : Word → ℝ} (h : Law m) (pre : SWord) (t : Table) :
    evalTable (Table.normTree pre t) (fun u => m (toWord u)) =
      evalTable t (fun u => m (toWord (revApp u pre))) := by
  induction t generalizing pre with
  | empty => rfl
  | node k a b c d e ha hb hc hd he =>
    have hpre (s : Sym) : (fun u => m (toWord (revApp u (s :: pre)))) =
        (fun u => m (toWord (revApp (s :: u) pre))) := rfl
    have hstep (t0 : Table) (ht0 : evalTable t0 (fun u => m (toWord u)) = (k : ℝ) * m (toWord pre)) :
        evalTable (Table.plus (Table.plus (Table.plus t0 (Table.normTree (.s0 :: pre) a))
          (Table.plus (Table.normTree (.s1 :: pre) b) (Table.normTree (.s2 :: pre) c)))
          (Table.plus (Table.normTree (.s3 :: pre) d) (Table.normTree (.s4 :: pre) e)))
          (fun u => m (toWord u)) =
          evalTable (.node k a b c d e) (fun u => m (toWord (revApp u pre))) := by
      simp only [evalTable_plus, ht0, ha, hb, hc, hd, he, evalTable, hpre]
      change _ = (k : ℝ) * m (toWord pre) + _ + _ + _ + _ + _; ring
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact hstep .empty (by simp [evalTable])
      | succ n => simp only [Table.normTree]; exact hstep _ (by rw [evalTable_mono, h.orient_eq])
    | negSucc n => simp only [Table.normTree]; exact hstep _ (by rw [evalTable_mono, h.orient_eq])

private theorem natAbs_cast_eq_abs (k : ℤ) : ((Int.ofNat (Int.natAbs k) : ℤ) : ℝ) = |(k : ℝ)| := by
  rw [Int.ofNat_eq_natCast, Int.cast_natCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem evalTable_mass (t : Table) (f : SWord → ℝ) (M : ℝ) (h : ∀ w, |f w| ≤ M) :
    evalTable t f ≤ (Table.mass t : ℝ) * M := by
  induction t generalizing f with
  | empty => simp [evalTable, Table.mass]
  | node k a b c d e ha hb hc hd he =>
    rw [evalTable, Table.mass]
    simp only [int_add, Int.cast_add, add_mul, natAbs_cast_eq_abs]
    have hh := ((le_abs_self ((k : ℝ) * f [])).trans_eq (abs_mul _ _)).trans
      (mul_le_mul_of_nonneg_left (h []) (abs_nonneg _))
    linarith only [hh, ha (fun w => f (.s0 :: w)) (fun w => h _),
      hb (fun w => f (.s1 :: w)) (fun w => h _), hc (fun w => f (.s2 :: w)) (fun w => h _),
      hd (fun w => f (.s3 :: w)) (fun w => h _), he (fun w => f (.s4 :: w)) (fun w => h _)]

private theorem evalTable_cap (t : Table) (f : SWord → ℝ) (h : ∀ w, |f w| ≤ f []) :
    evalTable t f ≤ (Table.cap t : ℝ) * f [] := by
  cases t with
  | empty => simp [evalTable, Table.cap]
  | node k a b c d e =>
    rw [evalTable, Table.cap]
    simp only [int_add, Int.cast_add, add_mul]
    linarith only [evalTable_mass a (fun w => f (.s0 :: w)) _ (fun _ => h _),
      evalTable_mass b (fun w => f (.s1 :: w)) _ (fun _ => h _),
      evalTable_mass c (fun w => f (.s2 :: w)) _ (fun _ => h _),
      evalTable_mass d (fun w => f (.s3 :: w)) _ (fun _ => h _),
      evalTable_mass e (fun w => f (.s4 :: w)) _ (fun _ => h _)]

private def depth : Table → ℕ
  | .empty => 0
  | .node _ a b c d e =>
    1 + max (depth a) (max (depth b) (max (depth c) (max (depth d) (depth e))))

private theorem depth_mono (w : SWord) (k : ℤ) : depth (Table.mono w k) ≤ w.length + 1 := by
  induction w with
  | nil => simp [Table.mono, depth]
  | cons s w ih => cases s <;> simp [Table.mono, depth] <;> omega

private theorem max5_of {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 : ℕ}
    (h1 : c1 ≤ max a1 b1) (h2 : c2 ≤ max a2 b2) (h3 : c3 ≤ max a3 b3)
    (h4 : c4 ≤ max a4 b4) (h5 : c5 ≤ max a5 b5) :
    max c1 (max c2 (max c3 (max c4 c5))) ≤
      max (max a1 (max a2 (max a3 (max a4 a5)))) (max b1 (max b2 (max b3 (max b4 b5)))) := by
  have m (x y u v : ℕ) (hx : x ≤ u) (hy : y ≤ v) : max x y ≤ max u v := max_le_max hx hy
  exact max_le (h1.trans (m _ _ _ _ (le_max_left _ _) (le_max_left _ _)))
    (max_le (h2.trans (m _ _ _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))))
      (max_le (h3.trans (m _ _ _ _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
        (max_le (h4.trans (m _ _ _ _ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
          (h5.trans (m _ _ _ _ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
            ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))))

private theorem depth_plus (p q : Table) : depth (Table.plus p q) ≤ max (depth p) (depth q) := by
  induction p generalizing q with
  | empty => simp [Table.plus, depth]
  | node k a b c d e ha hb hc hd he =>
    cases q with
    | empty => simp [Table.plus, depth]
    | node l p1 p2 p3 p4 p5 =>
      simp only [Table.plus, depth]
      exact (Nat.add_le_add_left (max5_of (ha p1) (hb p2) (hc p3) (hd p4) (he p5)) 1).trans_eq
        (Nat.add_max_add_left 1 _ _).symm

private theorem depth_mergePairs (xs : List Table) (d : ℕ) (h : ∀ t ∈ xs, depth t ≤ d) :
    ∀ t ∈ Table.mergePairs xs, depth t ≤ d := by
  match xs with
  | [] => intro _ ht; cases ht
  | [_] => exact h
  | x :: y :: rest =>
    intro t ht; simp only [Table.mergePairs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact (depth_plus x y).trans (max_le (h x (by simp)) (h y (by simp)))
    · exact depth_mergePairs rest d (fun u hu => h u (by simp [hu])) t ht

private theorem depth_mergeAll (fuel : ℕ) (xs : List Table) (d : ℕ) (h : ∀ t ∈ xs, depth t ≤ d) :
    depth (Table.mergeAll fuel xs) ≤ d := by
  induction fuel generalizing xs with
  | zero =>
    match xs with
    | [] | _ :: _ :: _ => simp [Table.mergeAll, depth]
    | [x] => exact h x (by simp)
  | succ fuel ih =>
    match xs with
    | [] => simp [Table.mergeAll, depth]
    | [x] => exact h x (by simp)
    | _ :: _ :: _ => exact ih _ (depth_mergePairs _ d h)

private theorem le_max5 {a1 a2 a3 a4 a5 n : ℕ}
    (h : max a1 (max a2 (max a3 (max a4 a5))) ≤ n) :
    a1 ≤ n ∧ a2 ≤ n ∧ a3 ≤ n ∧ a4 ≤ n ∧ a5 ≤ n := by
  rw [max_le_iff, max_le_iff, max_le_iff, max_le_iff] at h; exact h

private theorem depth_normTree (pre : SWord) (t : Table) (d : ℕ)
    (h : pre.length + depth t ≤ d + 1) : depth (Table.normTree pre t) ≤ d + 1 := by
  induction t generalizing pre with
  | empty => simp [Table.normTree, depth]
  | node k a b c d' e ha hb hc hd he =>
    simp only [depth] at h
    have hpre_le : pre.length ≤ d := Nat.le_of_succ_le_succ ((Nat.add_le_add_left (Nat.le_add_right 1 _) _).trans h)
    have hm : max (depth a) (max (depth b) (max (depth c) (max (depth d') (depth e)))) ≤ d - pre.length :=
      Nat.le_sub_of_add_le' (Nat.le_of_succ_le_succ (by
        simpa only [Nat.add_assoc, Nat.add_comm 1] using h))
    obtain ⟨m1, m2, m3, m4, m5⟩ := le_max5 hm
    have h1 := ha (.s0 :: pre) (by simp; omega)
    have h2 := hb (.s1 :: pre) (by simp; omega)
    have h3 := hc (.s2 :: pre) (by simp; omega)
    have h4 := hd (.s3 :: pre) (by simp; omega)
    have h5 := he (.s4 :: pre) (by simp; omega)
    have hstep (t0 : Table) (ht0 : depth t0 ≤ d + 1) :
        depth (Table.plus (Table.plus (Table.plus t0 (Table.normTree (.s0 :: pre) a))
          (Table.plus (Table.normTree (.s1 :: pre) b) (Table.normTree (.s2 :: pre) c)))
          (Table.plus (Table.normTree (.s3 :: pre) d') (Table.normTree (.s4 :: pre) e))) ≤ d + 1 :=
      (depth_plus _ _).trans (max_le ((depth_plus _ _).trans (max_le
        ((depth_plus _ _).trans (max_le ht0 h1)) ((depth_plus _ _).trans (max_le h2 h3))))
        ((depth_plus _ _).trans (max_le h4 h5)))
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact hstep .empty (by simp [depth])
      | succ n => exact hstep _ ((depth_mono _ _).trans (by rw [orient_len]; omega))
    | negSucc n => exact hstep _ ((depth_mono _ _).trans (by rw [orient_len]; omega))

private def symCode : Sym → ℕ
  | .s0 => 1 | .s1 => 2 | .s2 => 3 | .s3 => 4 | .s4 => 5

private def encS : SWord → ℕ
  | [] => 0
  | s :: w => symCode s + 6 * encS w

private theorem decodeGo_encS (fuel : ℕ) (w : SWord) (h : w.length ≤ fuel) :
    decodeGo fuel (encS w) = w := by
  induction fuel generalizing w with
  | zero => cases w <;> simp_all [decodeGo]
  | succ fuel ih =>
    cases w with
    | nil => rfl
    | cons s w =>
      simp only [List.length_cons] at h
      have hpos : encS (s :: w) ≠ 0 := by cases s <;> simp [encS, symCode]
      have hmod : encS (s :: w) % 6 = symCode s := by
        cases s <;> simp [encS, symCode, Nat.add_mul_mod_self_left]
      have hdiv : encS (s :: w) / 6 = encS w := by
        cases s <;> simp [encS, symCode, Nat.add_mul_div_left]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hk]; simp only [decodeGo]; rw [← hk, hmod, hdiv, ih w (by omega)]
      cases s <;> rfl

private theorem encS_append (w : SWord) (s : Sym) :
    encS (w ++ [s]) = encS w + symCode s * 6 ^ w.length := by
  induction w with
  | nil => simp [encS]
  | cons a w ih => simp [encS, ih, pow_succ]; ring

private def evalKV (xs : List (ℕ × ℤ)) (f : SWord → ℝ) : ℝ :=
  (xs.map fun p => (p.2 : ℝ) * f (decode p.1)).sum

private theorem evalKV_toKVGo (t : Table) (w : SWord) (acc : List (ℕ × ℤ))
    (hd : w.length + depth t ≤ 9) (f : SWord → ℝ) :
    evalKV (Table.toKVGo (encS w) (6 ^ w.length) t acc) f =
      evalTable t (fun u => f (w ++ u)) + evalKV acc f := by
  induction t generalizing w acc with
  | empty => simp [Table.toKVGo, evalTable]
  | node k a b c d e ha hb hc hd' he =>
    simp only [depth] at hd
    have hw_le : w.length ≤ 8 := Nat.le_of_succ_le_succ ((Nat.add_le_add_left (Nat.le_add_right 1 _) _).trans hd)
    have hm : max (depth a) (max (depth b) (max (depth c) (max (depth d) (depth e)))) ≤ 8 - w.length :=
      Nat.le_sub_of_add_le' (Nat.le_of_succ_le_succ (by
        simpa only [Nat.add_assoc, Nat.add_comm 1] using hd))
    obtain ⟨m1, m2, m3, m4, m5⟩ := le_max5 hm
    have hstep (s : Sym) : Nat.add (encS w) (Nat.mul (symCode s) (6 ^ w.length)) = encS (w ++ [s]) := by
      simp [encS_append]
    have hpow (s : Sym) : Nat.mul (6 ^ w.length) 6 = 6 ^ (w ++ [s]).length := by simp [pow_succ]
    have hrest (rest : List (ℕ × ℤ)) :
        evalKV (Table.toKVGo (Nat.add (encS w) (6 ^ w.length)) (Nat.mul (6 ^ w.length) 6) a
          (Table.toKVGo (Nat.add (encS w) (Nat.mul 2 (6 ^ w.length))) (Nat.mul (6 ^ w.length) 6) b
            (Table.toKVGo (Nat.add (encS w) (Nat.mul 3 (6 ^ w.length))) (Nat.mul (6 ^ w.length) 6) c
              (Table.toKVGo (Nat.add (encS w) (Nat.mul 4 (6 ^ w.length))) (Nat.mul (6 ^ w.length) 6) d
                (Table.toKVGo (Nat.add (encS w) (Nat.mul 5 (6 ^ w.length))) (Nat.mul (6 ^ w.length) 6) e rest))))) f =
          evalTable a (fun u => f (w ++ .s0 :: u)) + evalTable b (fun u => f (w ++ .s1 :: u)) +
          evalTable c (fun u => f (w ++ .s2 :: u)) + evalTable d (fun u => f (w ++ .s3 :: u)) +
          evalTable e (fun u => f (w ++ .s4 :: u)) + evalKV rest f := by
      rw [show Nat.add (encS w) (6 ^ w.length) = encS (w ++ [Sym.s0]) by simpa [symCode] using hstep .s0,
        show Nat.add (encS w) (Nat.mul 2 (6 ^ w.length)) = encS (w ++ [Sym.s1]) from hstep .s1,
        show Nat.add (encS w) (Nat.mul 3 (6 ^ w.length)) = encS (w ++ [Sym.s2]) from hstep .s2,
        show Nat.add (encS w) (Nat.mul 4 (6 ^ w.length)) = encS (w ++ [Sym.s3]) from hstep .s3,
        show Nat.add (encS w) (Nat.mul 5 (6 ^ w.length)) = encS (w ++ [Sym.s4]) from hstep .s4,
        show Nat.mul (6 ^ w.length) 6 = 6 ^ (w ++ [Sym.s0]).length from hpow .s0,
        ha (w ++ [Sym.s0]) _ (by simp; omega),
        show (w ++ [Sym.s0]).length = (w ++ [Sym.s1]).length by simp, hb (w ++ [Sym.s1]) _ (by simp; omega),
        show (w ++ [Sym.s1]).length = (w ++ [Sym.s2]).length by simp, hc (w ++ [Sym.s2]) _ (by simp; omega),
        show (w ++ [Sym.s2]).length = (w ++ [Sym.s3]).length by simp, hd' (w ++ [Sym.s3]) _ (by simp; omega),
        show (w ++ [Sym.s3]).length = (w ++ [Sym.s4]).length by simp, he (w ++ [Sym.s4]) rest (by simp; omega)]
      simp only [List.append_assoc, List.singleton_append]; ring
    have hdec : decode (encS w) = w := decodeGo_encS 8 w (by omega)
    cases k with
    | ofNat n =>
      cases n with
      | zero => simp only [Table.toKVGo, evalTable, Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_mul, zero_add]; exact hrest acc
      | succ n =>
        simp only [Table.toKVGo, evalTable, List.append_nil]
        change ((Int.ofNat n.succ : ℤ) : ℝ) * f (decode (encS w)) + evalKV _ f = _
        rw [hdec, hrest]; abel
    | negSucc n =>
      simp only [Table.toKVGo, evalTable, List.append_nil]
      change ((Int.negSucc n : ℤ) : ℝ) * f (decode (encS w)) + evalKV _ f = _
      rw [hdec, hrest]; abel

private theorem eqKV_eq {xs ys : List (ℕ × ℤ)} (h : eqKV xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [eqKV]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqKV] at h
    | cons y ys =>
      simp only [eqKV, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
      exact congrArg₂ List.cons (Prod.ext h.1.1 h.1.2) (ih h.2)

private theorem evalTable_fromKV (xs : List (ℕ × ℤ)) (h : xs.length ≤ 2048) (f : SWord → ℝ) :
    evalTable (fromKV xs) f = evalKV xs f := by
  rw [fromKV, evalTable_mergeAll 11 _ (by simpa using h)]
  simp only [evalKV, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => evalTable_mono _ _ f)

private theorem triRange_append_drop (k : ℕ) (xs : List DCol) :
    triRange k xs ++ triTables (xs.drop k) = triTables xs := by
  induction k generalizing xs with
  | zero => simp [triRange]
  | succ k ih => cases xs with | nil => rfl | cons u us => simp [triRange, triTables, ih]

private theorem triRange_len (k : ℕ) (xs : List DCol) : (triRange k xs).length ≤ k := by
  induction k generalizing xs with
  | zero => simp [triRange]
  | succ k ih => cases xs <;> simp [triRange]; exact ih _

private theorem triTables_len (xs : List DCol) : (triTables xs).length = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [triTables, ih]

private theorem rowList_len (u : DCol) (vs : List DCol) : (rowList u vs).length = vs.length := by
  induction vs with | nil => rfl | cons _ _ ih => simp [rowList, ih]

private theorem relTables_len (rg : List (List ℕ × ℤ)) : (relTables rg).length = rg.length := by
  induction rg with | nil => rfl | cons _ _ ih => simp [relTables, ih]

private theorem eval_rowList {m : Word → ℝ} (h : Law m) (u : DCol) (vs : List DCol) :
    ((rowList u vs).map fun t => evalTable t (fun w => m (toWord w))).sum =
      acc vs fun v => (2 * dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [rowList, List.map_cons, List.sum_cons, ih, acc_cons, evalTable_rawTerm h, h.seam_eq]; simp

private theorem eval_triTables {m : Word → ℝ} (h : Law m) (xs : List DCol) (hlen : xs.length ≤ 128) :
    ((triTables xs).map fun t => evalTable t (fun w => m (toWord w))).sum =
      acc xs fun u => acc xs fun v => (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    have hsym (v : DCol) :
        (dot v u : ℝ) * m ((toWord v.w).reverse ++ toWord u.w) =
          (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) := by
      have hd : dot v u = dot u v := by simp only [dot, int_add, int_mul]; ring
      rw [hd, ← h.rev ((toWord v.w).reverse ++ toWord u.w), List.reverse_append, List.reverse_reverse]
    rw [triTables, List.map_cons, List.sum_cons,
      evalTable_mergeAll 8 _ (by simp [rowList_len] at hlen ⊢; omega),
      List.map_cons, List.sum_cons, evalTable_rawTerm h, h.seam_eq, eval_rowList h,
      ih (by simp at hlen; omega), acc_cons, acc_cons]
    have hacc : acc us (fun v => acc (u :: us) fun w =>
        (dot v w : ℝ) * m ((toWord v.w).reverse ++ toWord w.w)) =
        acc us (fun v => (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w)) +
        acc us (fun v => acc us fun w =>
          (dot v w : ℝ) * m ((toWord v.w).reverse ++ toWord w.w)) := by
      simp_rw [acc_cons, hsym]; exact acc_add us _ _
    have h2 : acc us (fun v => (2 * dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w)) =
        acc us (fun v => (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w)) +
        acc us (fun v => (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w)) := by
      rw [← acc_add]; congr 1; funext v; ring
    rw [hacc, h2]; ring

private theorem Bounds.gram_dcols {m : Word → ℝ} {E : ℝ} (h : Bounds m E) :
    0 ≤ acc dcols fun u => acc dcols fun v =>
      (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) := by
  have heq (u v : DCol) :
      (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) =
        ((u.a * v.a : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) +
        ((u.b * v.b : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) +
        ((u.c * v.c : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) +
        ((u.d * v.d : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) +
        ((u.e * v.e : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) := by
    simp only [dot, int_add, int_mul, Int.cast_add, add_mul]
  simp_rw [heq, acc_add]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (h.gram dcols (fun c => toWord c.w) DCol.a) (h.gram dcols (fun c => toWord c.w) DCol.b))
    (h.gram dcols (fun c => toWord c.w) DCol.c)) (h.gram dcols (fun c => toWord c.w) DCol.d))
    (h.gram dcols (fun c => toWord c.w) DCol.e)

private theorem countSym_eq (s : Sym) (w : SWord) :
    countSym s w = (toWord w).count (toJ s) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [countSym, toWord, List.map_cons, List.count_cons, ih]
    by_cases h : x.beq s
    · rw [if_pos h, (beq_iff x s).mp h]; simp
    · rw [if_neg h]; have hn : toJ x ≠ toJ s := fun e => h ((beq_iff x s).mpr (toJ_inj e)); simp [hn]

private theorem oddSWord_sound (w : SWord) (h : oddSWord w = true) :
    ∃ i : J, Odd ((toWord w).count i) := by
  simp only [oddSWord, Bool.or_eq_true, beq_iff_eq, countSym_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact ⟨0, Nat.odd_iff.mpr h⟩
  · exact ⟨1, Nat.odd_iff.mpr h⟩
  · exact ⟨2, Nat.odd_iff.mpr h⟩
  · exact ⟨3, Nat.odd_iff.mpr h⟩
  · exact ⟨4, Nat.odd_iff.mpr h⟩

private theorem Bounds.subTable_ge {m : Word → ℝ} {E : ℝ} (h : Bounds m E) (w : SWord) (k : ℤ)
    (ho : oddSWord w = true) :
    -(|(k : ℝ)|) * E ≤ evalTable (subTable w k) (fun u => m (toWord u)) := by
  have hu := (le_abs_self ((k : ℝ) * ∑ i : J, m ((toWord w).map (Equiv.swap 0 i)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h.parity (toWord w) (oddSWord_sound w ho))
      (abs_nonneg _)))
  rw [Fin.sum_univ_five] at hu
  have h0 : (toWord w).map (Equiv.swap 0 0) = toWord w := by simp
  simp only [subTable, evalTable_plus, evalTable_rawTerm h.toLaw, mapSw0_eq, toJ, int_neg, Int.cast_neg]
  rw [h0] at hu
  linarith only [hu]

private theorem Law.revApp_nil_eq {m : Word → ℝ} (h : Law m) :
    (fun u => m (toWord (revApp u []))) = (fun u => m (toWord u)) := by
  funext u; rw [revApp_eq, List.append_nil]; simpa [toWord] using h.rev (toWord u)

private theorem eval_relsTable {m : Word → ℝ} {E : ℝ} (h : Bounds m E) :
    -(relWeight drels : ℝ) * E ≤ evalTable relsTable (fun u => m (toWord u)) := by
  rw [relsTable, evalTable_normTree h.toLaw, h.toLaw.revApp_nil_eq,
    evalTable_mergeAll 9 _ (by rw [relTables_len]; exact relGroups_len)]
  have hfn : ∀ (rg : List (List ℕ × ℤ)), (∀ g ∈ rg, g.1.length ≤ 64) →
      (expandRels rg).all (fun t => oddSWord t.1) = true →
      -(relWeight (expandRels rg) : ℝ) * E ≤
        ((relTables rg).map fun t => evalTable t (fun u => m (toWord u))).sum := by
    intro rg hgl ho
    induction rg with
    | nil => simp [expandRels, relWeight, relTables]
    | cons g rg ih =>
      rcases g with ⟨ws, k⟩
      simp only [expandRels, relTables, List.map_cons, List.sum_cons, List.all_append,
        Bool.and_eq_true] at ho ⊢
      rw [evalTable_mergeAll 6 _ (by simpa using hgl (ws, k) (by simp)), List.map_map]
      have hge_ws : ∀ (l : List ℕ), (l.map fun w => (decode w, k)).all (fun t => oddSWord t.1) = true →
          -(relWeight (l.map fun w => (decode w, k)) : ℝ) * E ≤
            (l.map fun w => evalTable (subTable (decode w) k) (fun u => m (toWord u))).sum := by
        intro l hl
        induction l with
        | nil => simp [relWeight]
        | cons w l ihl =>
          simp only [List.map_cons, List.all_cons, Bool.and_eq_true, relWeight, List.sum_cons,
            int_add, Int.cast_add, neg_add, add_mul, natAbs_cast_eq_abs] at hl ⊢
          exact add_le_add (h.subTable_ge (decode w) k hl.1) (ihl hl.2)
      have hrel_app : ∀ (a b : List (SWord × ℤ)), relWeight (a ++ b) = relWeight a + relWeight b := by
        intro a b; induction a with | nil => simp [relWeight] | cons _ _ iha => simp [relWeight, iha, add_assoc]
      rw [hrel_app, Int.cast_add, neg_add, add_mul]
      exact add_le_add (hge_ws ws ho.1) (ih (fun x hx => hgl x (by simp [hx])) ho.2)
  exact hfn relGroups (fun g hg => of_decide_eq_true (List.all_eq_true.mp relGroups_sublen g hg)) rels_odd

private theorem depth_rawTerm_le (w : SWord) (k : ℤ) (hw : w.length ≤ 8) :
    depth (Table.rawTerm w k) ≤ 9 := by
  unfold Table.rawTerm; dsimp only
  have := strip_len w k; have := strip_len (strip w k).1 (strip w k).2
  exact (depth_mono _ _).trans (by omega)

private theorem depth_triTables_le (xs : List DCol) (h : ∀ c ∈ xs, c.w.length ≤ 4) :
    ∀ t ∈ triTables xs, depth t ≤ 9 := by
  induction xs with
  | nil => intro _ ht; cases ht
  | cons u us ih =>
    intro t ht; simp only [triTables, List.mem_cons] at ht
    rcases ht with rfl | ht
    · apply depth_mergeAll; intro s hs; simp only [List.mem_cons] at hs
      have hu : u.w.length ≤ 4 := h u (by simp)
      rcases hs with rfl | hs
      · exact depth_rawTerm_le _ _ ((seam_len u.w u.w).trans (by omega))
      · have hmem : ∀ (vs : List DCol), (∀ v ∈ vs, v.w.length ≤ 4) →
            ∀ s ∈ rowList u vs, depth s ≤ 9 := by
          intro vs hvs s hs; induction vs with
          | nil => cases hs
          | cons v vs ihv =>
            simp only [rowList, List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact depth_rawTerm_le _ _ ((seam_len u.w v.w).trans (by have := hvs v (by simp); omega))
            · exact ihv (fun x hx => hvs x (by simp [hx])) hs
        exact hmem us (fun x hx => h x (by simp [hx])) s hs
    · exact ih (fun x hx => h x (by simp [hx])) t ht

private theorem depth_norm_merge (fuel : ℕ) (xs : List Table) (t : Table)
    (ht : t = Table.normTree [] (Table.mergeAll fuel xs))
    (h : ∀ u ∈ xs, depth u ≤ 9) : depth t ≤ 9 := by
  rw [ht]
  exact depth_normTree [] _ 8 (by rw [List.length_nil, Nat.zero_add]; exact depth_mergeAll fuel xs 9 h)

private theorem depth_half0 : depth half0Table ≤ 9 :=
  depth_norm_merge 6 (triRange 38 dcols) half0Table rfl fun t ht =>
    depth_triTables_le dcols (fun c hc => of_decide_eq_true (List.all_eq_true.mp cols_len c hc))
      t (triRange_append_drop 38 dcols ▸ List.mem_append_left _ ht)

private theorem depth_half1 : depth half1Table ≤ 9 :=
  depth_norm_merge 7 (triTables (dcols.drop 38)) half1Table rfl fun t ht =>
    depth_triTables_le dcols (fun c hc => of_decide_eq_true (List.all_eq_true.mp cols_len c hc))
      t (triRange_append_drop 38 dcols ▸ List.mem_append_right _ ht)

private theorem evalTable_of_toKV (t : Table) (xs : List (ℕ × ℤ))
    (heq : eqKV (Table.toKVGo 0 1 t []) xs = true)
    (hlen : xs.length ≤ 2048) (hd : depth t ≤ 9) (f : SWord → ℝ) :
    evalTable (fromKV xs) f = evalTable t f := by
  rw [evalTable_fromKV xs hlen f, ← eqKV_eq heq]
  simpa [encS, evalKV] using evalKV_toKVGo t [] [] (by simpa using hd) f

private theorem certificate_of {m : Word → ℝ} {E : ℝ} (h : Bounds m E) (he : 0 ≤ E)
    (t0 t1 tr : Table) (xs0 xs1 : List (ℕ × ℤ))
    (h0 : evalTable (fromKV xs0) (fun w => m (toWord w)) = evalTable t0 (fun w => m (toWord w)))
    (h1 : evalTable (fromKV xs1) (fun w => m (toWord w)) = evalTable t1 (fun w => m (toWord w)))
    (hgram : 0 ≤ evalTable t0 (fun w => m (toWord w)) + evalTable t1 (fun w => m (toWord w)))
    (hrel : -(639375844 : ℝ) * E ≤ evalTable tr (fun w => m (toWord w)))
    (hcap : Table.cap (Table.plus (Table.plus (fromKV xs0) (fromKV xs1)) tr) = -35546) :
    m [] ≤ 18000 * E := by
  let f : SWord → ℝ := fun w => m (toWord w)
  have hlo : -(639375844 : ℝ) * E ≤
      evalTable (Table.plus (Table.plus (fromKV xs0) (fromKV xs1)) tr) f := by
    rw [evalTable_plus, evalTable_plus, h0, h1]; linarith only [hgram, hrel]
  have hhi := evalTable_cap (Table.plus (Table.plus (fromKV xs0) (fromKV xs1)) tr) f
    (fun w => h.bounded (toWord w))
  rw [hcap] at hhi
  have hle := hlo.trans hhi; norm_num at hle
  have hm : (0 : ℝ) ≤ m [] := (abs_nonneg _).trans (h.bounded [])
  change 35546 * m [] ≤ 639375844 * E at hle
  linarith only [hle, he, hm]

/-- Conclusion of the integer calculation, valid for every admissible moment functional. -/
theorem certificate {m : Word → ℝ} {E : ℝ} (h : Bounds m E) (he : 0 ≤ E) :
    m [] ≤ 18000 * E := by
  refine certificate_of h he half0Table half1Table relsTable target0 target1
    (evalTable_of_toKV half0Table target0 half0_ok target0_len depth_half0 _)
    (evalTable_of_toKV half1Table target1 half1_ok target1_len depth_half1 _) ?_ ?_ final_cap_eq
  · rw [half0Table, half1Table, evalTable_normTree h.toLaw, evalTable_normTree h.toLaw,
      h.toLaw.revApp_nil_eq,
      evalTable_mergeAll 6 _ ((triRange_len 38 dcols).trans (by decide)),
      evalTable_mergeAll 7 _ (by rw [triTables_len, List.length_drop]; have := dcols_len; omega),
      ← List.sum_append, ← List.map_append, triRange_append_drop,
      eval_triTables h.toLaw dcols dcols_len]
    exact h.gram_dcols
  · have hr := eval_relsTable h
    rwa [rels_weight, show ((639375844 : ℤ) : ℝ) = 639375844 by norm_num] at hr

end
end MIPStar.LowerBd.Five
