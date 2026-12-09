import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Order.Lattice
import SepAlg.Named

/-!
# Cancellation for monotone operators

The tactic `ac_cancel` simplifies a goal `a₁ ∘ ⋯ ∘ aₙ ≤ b₁ ∘ ⋯ ∘ bₘ` for any binary
operator `∘` on a preorder that is associative, commutative and monotone in both arguments.
It matches factors on the left with factors on the right, removes them, and leaves the
residual entailment. Matching is up to associativity and commutativity.

* `ac_cancel` cancels every factor that occurs on both sides.
* `ac_cancel [e₁, …, eₖ]` cancels exactly the pairs given by the entailments
  `eᵢ : aᵢ ≤ bᵢ`, in the style of `refine`:
  * `_` holes act as pattern variables, solved by matching against the factors;
  * `?_` holes become new goals;
  * an entailment may be a lemma `∀ xs, h₁ → ⋯ → hₖ → a ≤ b`, instantiated as by `apply`: the
    variables are solved by matching, and the hypotheses `hᵢ` become new goals. Such a lemma
    is a *rule*: it is used as many times as it matches. A closed entailment is used once.

  These goals are the only side conditions the tactic produces.

  For example, `ac_cancel [(?_ : x ↦ _ ≤ x ↦ _)]` cancels the `x` factors on both sides
  and leaves an entailment between them as a side goal, and with
  `pt_le_of_eq : v = v' → (l ↦ v) ≤ (l ↦ v')`, `ac_cancel [pt_le_of_eq]` pairs every
  points-to factor with one on the same lens, and leaves the equations between their values.

In separation logic it is available as `sep_cancel` (`SepAlg.Tactic`).

Operators are recognised through the class `MonoOp`, with instances for `*` (ordered
multiplication, including separating conjunction on assertions), `+`, `⊔` and `⊓`. When a
side runs out of factors, the operator's unit is used if it has one (`Std.LawfulIdentity`;
`⊥` for `⊔` and `⊤` for `⊓` are registered here). With no operator on either side, each side
is one factor, and the pair is matched as any.

The design follows the `sep_cancel` and `sep_solve` tactics of the Isabelle/HOL
separation-algebra library, generalised from separating conjunction to monotone operators.
-/

namespace SepAlg

/-- A binary operator on a preorder that is monotone in both arguments. -/
class MonoOp {α : Type*} [Preorder α] (op : α → α → α) : Prop where
  mono {a b c d : α} : a ≤ b → c ≤ d → op a c ≤ op b d

theorem MonoOp.mono' {α : Type*} [Preorder α] (op : α → α → α) [MonoOp op] {a b c d : α}
    (h₁ : a ≤ b) (h₂ : c ≤ d) : op a c ≤ op b d :=
  MonoOp.mono h₁ h₂

instance MonoOp.mul {α : Type*} [Mul α] [Preorder α] [MulLeftMono α] [MulRightMono α] :
    MonoOp (α := α) (· * ·) :=
  ⟨mul_le_mul'⟩

instance MonoOp.add {α : Type*} [Add α] [Preorder α] [AddLeftMono α] [AddRightMono α] :
    MonoOp (α := α) (· + ·) :=
  ⟨add_le_add⟩

instance MonoOp.sup {α : Type*} [SemilatticeSup α] : MonoOp (α := α) (· ⊔ ·) :=
  ⟨sup_le_sup⟩

instance MonoOp.inf {α : Type*} [SemilatticeInf α] : MonoOp (α := α) (· ⊓ ·) :=
  ⟨inf_le_inf⟩

/-- `⊥` is the unit of `⊔`: what `ac_cancel` leaves on a side whose disjuncts all cancel. -/
instance {α : Type*} [SemilatticeSup α] [OrderBot α] : Std.LawfulIdentity (α := α) (· ⊔ ·) ⊥ where
  left_id := bot_sup_eq
  right_id := sup_bot_eq

/-- `⊤` is the unit of `⊓`: what `ac_cancel` leaves on a side whose conjuncts all cancel. -/
instance {α : Type*} [SemilatticeInf α] [OrderTop α] : Std.LawfulIdentity (α := α) (· ⊓ ·) ⊤ where
  left_id := top_inf_eq
  right_id := inf_top_eq

theorem cancel_aux {α : Type*} [Preorder α] {op : α → α → α} [MonoOp op]
    {L R CL CR L' R' : α} (hl : L = op CL L') (hr : R = op CR R') (hc : CL ≤ CR)
    (h : L' ≤ R') : L ≤ R := by
  rw [hl, hr]
  exact MonoOp.mono hc h

theorem cancel_aux₀ {α : Type*} [Preorder α] {L R CL CR : α} (hl : L = CL) (hr : R = CR)
    (hc : CL ≤ CR) : L ≤ R := by
  rw [hl, hr]
  exact hc

namespace Cancel

open Lean Meta Elab Tactic

/-- Whether `e` is `op x y`, up to the instances `op` is built from: a product rewritten by a
Mathlib lemma (`Finset.prod_insert`, say) reaches `*` through another path of instances. -/
def isOpApp (op e : Expr) : MetaM Bool := do
  unless e.isApp && e.appFn!.isApp do return false
  let f := e.appFn!.appFn!
  if f == op then return true
  unless f.getAppFn == op.getAppFn do return false
  withNewMCtxDepth <| withReducibleAndInstances <| isDefEq f op

/-- The factors of `e` with respect to `op`. -/
partial def factors (op e : Expr) : MetaM (Array Expr) := do
  let e ← instantiateMVars e
  if ← isOpApp op e then
    return (← factors op e.appFn!.appArg!) ++ (← factors op e.appArg!)
  else
    return #[e]

/-- The operator heading `e`, if it is a `MonoOp` on `α`. -/
def monoOpOf? (α e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  unless e.isApp && e.appFn!.isApp do return none
  let op := e.appFn!.appFn!
  unless ← isDefEq (← inferType op) (← mkArrow α (← mkArrow α α)) do return none
  match ← synthInstance? (← mkAppM ``MonoOp #[op]) with
  | some _ => return some op
  | none => return none

/-- The unit of `op`, if it has one. -/
def unitOf? (α op : Expr) : MetaM (Option Expr) := do
  let e ← mkFreshExprMVar α
  let u ← getLevel α
  let cls := mkApp3 (mkConst ``Std.LawfulIdentity [u]) α op e
  match ← synthInstance? cls with
  | some _ => return some (← instantiateMVars e)
  | none => return none

/-- Fold a nonempty list of factors with `op`. -/
def fold (op : Expr) (es : List Expr) : Expr :=
  match es with
  | [] => op  -- unreachable
  | e :: rest => rest.foldl (fun acc x => mkApp2 op acc x) e

/-- Prove an equation up to associativity, commutativity and units. The goal's metavariables
are frozen: `ac_rfl` normalises every associative operator it finds, including those inside
the factors, and could otherwise assign them. -/
def proveAC (eq : Expr) : TacticM Expr := withNewMCtxDepth do
  let m ← mkFreshExprMVar eq
  let gs ← Tactic.run m.mvarId! (evalTactic (← `(tactic| ac_rfl)))
  unless gs.isEmpty do throwError "ac_cancel: could not rearrange{indentExpr eq}"
  instantiateMVars m

/-- Find and remove the first unused factor among `fs` that unifies with `p`. With `byName`, a
named pattern `x ∷ q` matches only a factor named `x` (`Named.matchNamed`). -/
def takeMatch (p : Expr) (fs : Array Expr) (used : Array Bool) (byName := true) :
    MetaM (Option (Expr × Array Bool)) := do
  for i in [0:fs.size] do
    if !used[i]! then
      -- a failed unification may still have assigned metavariables: undo it
      let s ← saveState
      if ← (if byName then Named.matchNamed p fs[i]! else isDefEq p fs[i]!) then
        return some (fs[i]!, used.set! i true)
      s.restore
  return none

/-- Find unused factors `l` on the left and `r` on the right with `a` unifying with `l` and `b`
with `r`, trying every left candidate. -/
def matchPair (a b : Expr) (ls rs : Array Expr) (usedL usedR : Array Bool) :
    MetaM (Option (Expr × Expr × Array Bool × Array Bool)) := do
  for i in [0:ls.size] do
    if !usedL[i]! then
      let s ← saveState
      if ← Named.matchNamed a ls[i]! then
        if let some (r, usedR') ← takeMatch b rs usedR then
          return some (ls[i]!, r, usedL.set! i true, usedR')
      s.restore
  return none

/-- One use of a hint. Elaborates it afresh, instantiates its arguments as by `apply`, and
matches its conclusion against unused factors. Returns whether the hint is a rule (has
arguments), and on success the matched pair, its proof, the new side goals and the updated
usage. -/
def useHint (stx : Syntax) (ls rs : Array Expr) (usedL usedR : Array Bool) :
    TacticM (Bool × Option (Expr × Expr × Expr × List MVarId × Array Bool × Array Bool)) := do
  -- a bare lemma name keeps all its arguments, as with `apply`; other terms may contain holes
  let (h₀, gs) ← if stx.isIdent then
      pure ((← elabTermForApply stx (mayPostpone := true)), [])
    else
      elabTermWithHoles stx none `ac_cancel (allowNaturalHoles := true)
  let ty₀ ← instantiateMVars (← inferType h₀)
  -- `_` holes are pattern variables, solved by matching against the factors
  let holes ← (← getMVars ty₀).filterM fun m => return !gs.contains m
  for m in holes do m.setKind .natural
  -- a lemma `∀ xs, hyps → a ≤ b` is instantiated as by `apply`
  let (args, binfos, concl) ← forallMetaTelescope ty₀
  let isRule := !args.isEmpty
  let some (_, a, b) := concl.le? |
    throwError "ac_cancel: expected an entailment `_ ≤ _`, got{indentExpr ty₀}"
  let some (l, r, usedL', usedR') ← matchPair a b ls rs usedL usedR | return (isRule, none)
  -- remaining arguments: instances are synthesised, hypotheses become side goals
  for arg in args, bi in binfos do
    let arg ← instantiateMVars arg
    if arg.isMVar && bi.isInstImplicit then
      unless ← isDefEq arg (← synthInstance (← inferType arg)) do
        throwError "ac_cancel: could not synthesise{indentExpr (← inferType arg)}"
  -- The hint's own pattern variables must be solved; the goal's may stay, matched as they are.
  for m in holes do
    unless ← m.isAssigned do
      throwError "ac_cancel: could not solve the pattern{indentExpr (← instantiateMVars concl)}"
  let mut hyps : List MVarId := []
  for arg in args do
    let arg ← instantiateMVars arg
    if arg.isMVar then
      let m := arg.mvarId!
      if ← isProp (← inferType arg) then
        m.setKind .syntheticOpaque
        hyps := hyps ++ [m]
      else
        throwError "ac_cancel: could not determine the argument{indentExpr arg}"
  let p ← instantiateMVars (mkAppN h₀ args)
  return (isRule, some (l, r, p, gs ++ hyps, usedL', usedR'))

/-- The core of `ac_cancel`. With no entailments, every common factor is cancelled. With
entailments `eᵢ : aᵢ ≤ bᵢ`, exactly those pairs are cancelled. -/
def run (hints : Array Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some (α, lhs, rhs) := tgt.le? | throwError "ac_cancel: goal is not of the form `_ ≤ _`"
    let some op ← (do
        if let some op ← monoOpOf? α lhs then return some op
        monoOpOf? α rhs) | do
      -- One factor on each side: the pair itself, matched as any other.
      if hints.isEmpty then
        unless ← withReducible (isDefEq lhs rhs) do
          throwError "ac_cancel: no monotone operator (`MonoOp`) found in{indentExpr tgt}"
        g.assign (← mkAppM ``le_refl #[lhs])
        replaceMainGoal []
        return
      for stx in hints do
        let s ← saveState
        let (_, res) ← useHint stx #[lhs] #[rhs] #[false] #[false]
        if let some (_, _, p, gs, _, _) := res then
          g.assign p
          replaceMainGoal gs
          return
        s.restore
      throwError "ac_cancel: no hint matches{indentExpr tgt}"
    let ls ← factors op lhs
    let rs ← factors op rhs
    let mut usedL := Array.replicate ls.size false
    let mut usedR := Array.replicate rs.size false
    -- pairs (left factor, right factor, proof of left ≤ right)
    let mut pairs : Array (Expr × Expr × Expr) := #[]
    let mut sideGoals : List MVarId := []
    if hints.isEmpty then
      for i in [0:ls.size] do
        if let some (r, usedR') ← withReducible (takeMatch ls[i]! rs usedR (byName := false)) then
          usedR := usedR'
          usedL := usedL.set! i true
          pairs := pairs.push (ls[i]!, r, ← mkAppM ``le_refl #[ls[i]!])
    else
      for stx in hints do
        -- a closed entailment is used once; a lemma with arguments is a rule, used as many
        -- times as it matches
        let mut uses := 0
        let mut again := true
        while again do
          let (isRule, res) ← useHint stx ls rs usedL usedR
          match res with
          | some (l, r, p, gs, usedL', usedR') =>
            usedL := usedL'
            usedR := usedR'
            pairs := pairs.push (l, r, p)
            sideGoals := sideGoals ++ gs
            uses := uses + 1
            again := isRule
          | none =>
            if uses == 0 then
              throwError "ac_cancel: the hint{indentD stx}\nmatches no pair of factors"
            again := false
    if pairs.isEmpty then throwError "ac_cancel: no common factors"
    let restL := (ls.zip usedL).filterMap fun (x, u) => if u then none else some x
    let restR := (rs.zip usedR).filterMap fun (x, u) => if u then none else some x
    let cl := fold op (pairs.map (·.1)).toList
    let cr := fold op (pairs.map (·.2.1)).toList
    let hc ← pairs[1:].foldlM (init := pairs[0]!.2.2)
      fun acc (_, _, p) => mkAppM ``MonoOp.mono' #[op, acc, p]
    if restL.isEmpty && restR.isEmpty then
      let hl ← proveAC (← mkEq lhs cl)
      let hr ← proveAC (← mkEq rhs cr)
      g.assign (← mkAppM ``cancel_aux₀ #[hl, hr, hc])
      replaceMainGoal sideGoals
    else
      let unit ← unitOf? α op
      let side (rest : Array Expr) : MetaM Expr := do
        if rest.isEmpty then
          match unit with
          | some u => return u
          | none =>
            throwError "ac_cancel: a side has no factors left, and the operator has no unit"
        else return fold op rest.toList
      let l' ← side restL
      let r' ← side restR
      let hl ← proveAC (← mkEq lhs (mkApp2 op cl l'))
      let hr ← proveAC (← mkEq rhs (mkApp2 op cr r'))
      let newGoal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[l', r'])
      g.assign (← mkAppOptM ``cancel_aux
        #[none, none, op, none, none, none, none, none, none, none, hl, hr, hc, newGoal])
      replaceMainGoal (newGoal.mvarId! :: sideGoals)

/-- Cancel common factors of a monotone operator on both sides of `_ ≤ _`.
`ac_cancel [e₁, …]` cancels exactly the pairs given by the entailments `eᵢ`. -/
syntax (name := acCancel) "ac_cancel" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ac_cancel) => run #[]
  | `(tactic| ac_cancel [$hs,*]) => run (hs.getElems.map (·.raw))

/-! ### Naming the factors -/

/-- The factors of `e` named in order by `names` (`none` leaves one unnamed), the shape of `e`
kept, so that the result is `e` by definition. -/
partial def nameLeaves (op e : Expr) : StateT (List (Option String)) MetaM Expr := do
  if ← isOpApp op e then
    let l ← nameLeaves op e.appFn!.appArg!
    let r ← nameLeaves op e.appArg!
    return mkApp2 e.appFn!.appFn! l r
  match ← get with
  | [] => return e
  | n :: ns =>
    set ns
    match n with
    | some n => mkAppM ``named #[mkStrLit n, Named.strip e]
    | none => return e

/-- `name_factors x y _ z` names the factors on the left of `_ ≤ _`, in order: `x ∷ A * y ∷ B`.
`_` leaves a factor as it is, and factors beyond the names given are left unnamed. Naming changes
nothing proved; a factor already named is renamed. -/
syntax (name := nameFactors) "name_factors" (ppSpace colGt binderIdent)+ : tactic

elab_rules : tactic
  | `(tactic| name_factors $ns*) => withMainContext do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let some (α, lhs, rhs) := tgt.le? | throwError "name_factors: goal is not of the form `_ ≤ _`"
    let names := ns.toList.map fun (n : TSyntax ``binderIdent) => match n with
      | `(binderIdent| $x:ident) => some (toString x.getId)
      | _ => none
    let lhs' ← match ← monoOpOf? α lhs with
      | some op =>
        let count := (← factors op lhs).size
        if names.length > count then
          throwError "name_factors: {names.length} names for {count} factors"
        pure (← (nameLeaves op lhs).run names).1
      | none =>
        -- one factor
        match names with
        | [some n] => mkAppM ``named #[mkStrLit n, Named.strip lhs]
        | [none] => pure lhs
        | _ => throwError "name_factors: {names.length} names for one factor"
    let tgt' ← mkAppM ``LE.le #[lhs', rhs]
    replaceMainGoal [← g.replaceTargetDefEq tgt']

end Cancel

end SepAlg
