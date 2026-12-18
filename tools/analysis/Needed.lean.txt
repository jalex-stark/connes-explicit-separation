import scratch.connes.DoubleGames
import scratch.connes.Clip57
open Lean Elab Command

def refsOf (ci : ConstantInfo) : Array Name := Id.run do
  let mut refs := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
  match ci with
  | .inductInfo v => refs := refs ++ v.ctors.toArray
  | .ctorInfo v => refs := refs.push v.induct
  | .recInfo v => refs := refs ++ v.all.toArray
  | _ => pure ()
  return refs

abbrev Key := Name × Nat × Nat

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (c : Name) : Name := match env.getModuleIdxFor? c with | some i => mods[i.toNat]! | none => .anonymous
  let isProj (m : Name) : Bool := (`scratch).isPrefixOf m || (`LeanMipstar).isPrefixOf m
  -- declaration groups for all project constants
  let mut owner : Std.HashMap Name Key := {}
  let mut members : Std.HashMap Key (Array Name) := {}
  let mut consts : Array (Name × ConstantInfo) := #[]
  for (c, ci) in env.constants.map₁.toList do
    if isProj (modOf c) then consts := consts.push (c, ci)
  for (c, _) in consts do
    let mut n := c
    let mut found : Option (Nat × Nat) := none
    for _ in [0:12] do
      if let some r ← findDeclarationRanges? n then
        if modOf n == modOf c then
          found := some (r.range.pos.line, r.range.endPos.line); break
      match n with
      | .str p _ => n := p
      | .num p _ => n := p
      | .anonymous => break
    let k : Key := match found with
      | some (a, b) => (modOf c, a, b)
      | none => (modOf c, 0, 1000000 + (hash c).toNat % 1000000000)
    owner := owner.insert c k
    members := members.insert k ((members.getD k #[]).push c)
  -- needed constants, closed under "same declaration"
  let mut K : Std.HashSet Name := {}
  let mut stack : List Name := [`MIPStar.Connes.Double.First.closed, `MIPStar.Connes.Clip57.separation]
  while !stack.isEmpty do
    let c := stack.head!
    stack := stack.tail!
    if K.contains c then continue
    K := K.insert c
    let some ci := env.find? c | continue
    for r in refsOf ci do
      if !K.contains r then stack := r :: stack
    if let some k := owner.get? c then
      for r in members.getD k #[] do
        if !K.contains r then stack := r :: stack
  let mut N : Std.HashSet Name := {}
  for c in K.toList do
    let m := modOf c
    if isProj m then N := N.insert m
  -- bad groups inside N modules: fixpoint
  let mut bad : Std.HashSet Key := {}
  let mut changed := true
  while changed do
    changed := false
    for (c, ci) in consts do
      if !N.contains (modOf c) then continue
      let some k := owner.get? c | continue
      if bad.contains k then continue
      let mut isBad := false
      for r in refsOf ci do
        let m := modOf r
        if isProj m && !N.contains m then isBad := true; break
        if let some k' := owner.get? r then
          if k' != k && bad.contains k' then isBad := true; break
      if isBad then
        bad := bad.insert k; changed := true
  let mut s := ""
  for k in bad.toList do
    let cs := members.getD k #[]
    for c in cs do
      if K.contains c then s := s ++ s!"CONFLICT {c}\n"
    let shortest := cs.foldl (fun a b => if b.toString.length < a.toString.length then b else a) cs[0]!
    s := s ++ s!"{k.1} {k.2.1} {k.2.2} {shortest}\n"
  IO.FS.writeFile "BAD.txt" s
  let mut t := ""
  for m in N.toList do t := t ++ s!"{m}\n"
  IO.FS.writeFile "N3.txt" t
