import CM.Surface.Syntax

/-!
# Late interpretation of syntax

All source-dependent control, including emphasis scopes nested in images
and links, has already completed. Interpretation only looks up key payloads
and maps the syntax to the target tree. It needs no access to the source.
-/
namespace CM.Surface
open Whole

def value (env : Refs) : Destination → Target
  | .direct t => t
  | .reference k => env[k]?.getD default

def evalInline (env : Refs) : Inline → CM.Inline
  | .text s => .text s
  | .code s => .code s
  | .raw s => .raw s
  | .softBreak => .softBreak
  | .hardBreak => .hardBreak
  | .emph xs => .emph (xs.map (evalInline env))
  | .strong xs => .strong (xs.map (evalInline env))
  | .link d xs => .link (value env d) (xs.map (evalInline env))
  | .image d xs => .image (value env d) (xs.map (evalInline env))

def evalTree (env : Refs) : Tree → CM.Tree
  | .para xs => .para (xs.map (evalInline env))
  | .heading n xs => .heading n (xs.map (evalInline env))
  | .thematic => .thematic
  | .code info content => .code info content
  | .raw html => .raw html
  | .quote ts => .quote (ts.map (evalTree env))
  | .list n t items => .list n t (items.map (fun ts => ts.map (evalTree env)))
decreasing_by
  all_goals simp_wf
  all_goals first
    | (rename_i h₁ x h₂; have := List.sizeOf_lt_of_mem h₁; have := List.sizeOf_lt_of_mem h₂; omega)
    | (rename_i h; have := List.sizeOf_lt_of_mem h; omega)

def interpret (d : Document) : CM.Document :=
  d.trees.map (evalTree (References.collect {} d.definitions))

variable (env : Refs)

theorem eval_literal (x : CM.Inline) : evalInline env (literal x) = x := by
  induction x using literal.induct <;> rw [literal,evalInline]
  all_goals
    rename_i ih
    rw [List.map_map]
    have e := List.map_congr_left (f := evalInline env ∘ literal) (g := id) ih
    rw [e,List.map_id] <;> rfl

theorem eval_destination (g : Deferred.Gift) :
    value env (destination g) = g.value (ExtRefs.project id env) := by
  cases g with
  | literal => rfl
  | key k => simp [destination,value,Deferred.Gift.value,ExtRefs.project]

namespace Pending

def item : Item → InlineGrammar.Item
  | .node v => .node (evalInline env v)
  | .run d => .run d

theorem item_lift (x : InlineGrammar.Item) : item env (liftItem x) = x := by
  cases x <;> simp [liftItem,item,eval_literal]

theorem eval_yield (x : Item) :
    evalInline env (yieldNode x) = InlineGrammar.yieldNode (item env x) := by
  cases x <;> simp [yieldNode,item,evalInline,InlineGrammar.yieldNode]

private def matchResult (p : InlineGrammar.Delim × List Inline × Stack) :=
  (p.1,p.2.1.map (evalInline env),p.2.2.map (item env))

theorem eval_nearest (d : InlineGrammar.Delim) (body : List Inline) (xs : Stack) :
    InlineGrammar.nearest d (body.map (evalInline env)) (xs.map (item env)) =
    (nearest d body xs).map (matchResult env) := by
  induction xs generalizing body with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | node v => exact ih (v :: body)
    | run a =>
      simp only [List.map_cons,item,InlineGrammar.nearest,nearest]
      split
      · rfl
      · simpa only [List.map_cons,eval_yield,item] using ih (yieldNode (.run a) :: body)

private theorem eval_pair (b : Bool) (xs : List Inline) :
    evalInline env (if b then .strong xs else .emph xs) =
      if b then CM.Inline.strong (xs.map (evalInline env))
      else CM.Inline.emph (xs.map (evalInline env)) := by
  cases b <;> simp [evalInline]

private theorem eval_residual (d : InlineGrammar.Delim) (n : Nat) (xs : Stack) :
    (if d.left > n then Item.run {d with left := d.left - n} :: xs else xs).map (item env) =
    if d.left > n then InlineGrammar.Item.run {d with left := d.left - n} :: xs.map (item env)
    else xs.map (item env) := by
  split <;> rfl

theorem eval_close (xs : Stack) (d : InlineGrammar.Delim) :
    (closeRun xs d).map (item env) = InlineGrammar.closeRun (xs.map (item env)) d := by
  induction xs, d using closeRun.induct with
  | case1 s d h =>
    have e := eval_nearest env d [] s
    rw [List.map_nil,h] at e
    rw [closeRun,h,InlineGrammar.closeRun,e]
    rfl
  | case2 s d op body rest h p =>
    have e := eval_nearest env d [] s
    rw [List.map_nil,h] at e
    change _ = some (op,body.map (evalInline env),rest.map (item env)) at e
    rw [closeRun,InlineGrammar.closeRun]
    simp only [h,p,e,Option.map_some,matchResult,List.map_cons,item]
  | case3 s d op body rest h b p n residual paired again ih =>
    simp only [paired,residual,n,dite_eq_ite] at again ih
    have e := eval_nearest env d [] s
    rw [List.map_nil,h] at e
    change _ = some (op,body.map (evalInline env),rest.map (item env)) at e
    rw [closeRun,InlineGrammar.closeRun]
    simp only [h,p,e,Option.map_some,matchResult,if_pos again]
    simpa only [List.map_cons,item,eval_pair,eval_residual] using ih
  | case4 s d op body rest h b p n done =>
    simp only [n,dite_eq_ite] at done
    have e := eval_nearest env d [] s
    rw [List.map_nil,h] at e
    change _ = some (op,body.map (evalInline env),rest.map (item env)) at e
    rw [closeRun,InlineGrammar.closeRun]
    simp only [h,p,e,Option.map_some,matchResult,if_neg done,List.map_cons,item,
      eval_pair,eval_residual]

theorem eval_reduce (s : Stack) (x : Item) :
    (reduceItem s x).map (item env) =
    InlineGrammar.reduceItem (s.map (item env)) (item env x) := by
  cases x with
  | node => rfl
  | run d =>
    cases h : d.closes <;> simp only [reduceItem,item,InlineGrammar.reduceItem,h,
      Bool.false_eq_true,↓reduceIte,List.map_cons,eval_close]

private theorem eval_fold (xs acc : Stack) :
    (xs.foldl reduceItem acc).map (item env) =
    (xs.map (item env)).foldl InlineGrammar.reduceItem (acc.map (item env)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih,eval_reduce]

private theorem eval_output (xs : Stack) (acc : List Inline) :
    (xs.foldl (fun out t => yieldNode t :: out) acc).map (evalInline env) =
    (xs.map (item env)).foldl (fun out t => InlineGrammar.yieldNode t :: out)
      (acc.map (evalInline env)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih,List.map_cons,eval_yield]

theorem eval_resolve (xs : Stack) :
    (resolve xs).map (evalInline env) = InlineGrammar.resolve (xs.map (item env)) := by
  rw [resolve,InlineGrammar.resolve,eval_output,eval_fold,List.map_reverse]; rfl

theorem eval_execute (commands : List Deferred.Action) :
    (execute commands).map (item env) = Deferred.execute (ExtRefs.project id env) commands := by
  induction commands with
  | nil => rfl
  | cons a commands ih =>
    cases a with
    | push xs =>
      rw [execute,Deferred.execute,List.map_append,ih,List.map_map]
      have eq : item env ∘ liftItem = id := funext (item_lift env)
      rw [eq,List.map_id]
    | wrap img g count =>
      cases img <;> simp only [execute,Deferred.execute,List.map_cons,item,evalInline,eval_destination,
        eval_resolve,List.map_take,List.map_drop,ih,Bool.false_eq_true,↓reduceIte]

end Pending

/-- For a fixed syntactic choice, evaluation commutes with all commands
and delimiter reductions, even for a replacement interpretation table. -/
theorem eval_inlines (m : Deferred.Presence) (s : String) :
    (inlines m s).map (evalInline env) = Deferred.render m (ExtRefs.project id env) s := by
  rw [inlines,Deferred.render,Pending.eval_resolve,Pending.eval_execute]

theorem eval_tree (m : Deferred.Presence) (b : Block) :
    evalTree env (tree m b) =
    resolveBlock (Deferred.render m (ExtRefs.project id env)) b := by
  induction b using tree.induct with
  | case1 | case2 => rw [tree,evalTree,eval_inlines,resolveBlock]
  | case3 | case4 | case5 => rw [tree,evalTree,resolveBlock]
  | case6 bs ih =>
    rw [tree,evalTree,resolveBlock,List.map_map]
    exact congrArg CM.Tree.quote (List.map_congr_left ih)
  | case7 n t items ih =>
    rw [tree,evalTree,resolveBlock,List.map_map]
    congr 1
    apply List.map_congr_left
    intro bs h
    simp only [Function.comp_apply,List.map_map]
    exact List.map_congr_left (ih bs h)

private theorem keySet_contains (xs : Std.HashSet String) (r : Refs) (w : References.Tape)
    (h : ∀ k, xs.contains k = r.contains k) (k : String) :
    (keySet xs w).contains k = (References.collect r w).contains k := by
  induction w generalizing xs r with
  | nil => exact h k
  | cons a w ih =>
    apply ih (xs.insert a.1.val) (r.insertIfNew a.1.val a.2)
    intro j
    rw [Std.HashSet.contains_insert,Std.HashMap.contains_insertIfNew,h]

theorem presence_eq (w : References.Tape) :
    presence w = Deferred.present (References.collect {} w) := by
  funext k
  have h := keySet_contains {} {} w (by simp) k.val
  unfold presence Deferred.present ExtRefs.project
  simp only [h,Std.HashMap.contains_eq_isSome_getElem?]
  cases (References.collect {} w)[k.val]? <;> rfl

/-- Replacing definition payloads, while keeping the same sequence of
keys, cannot affect the chosen inline constructors or destinations. -/
theorem same_syntax (bs : List Block) (w u : References.Tape)
    (h : w.map Prod.fst = u.map Prod.fst) : (build bs w).trees = (build bs u).trees := by
  have e : keySet {} w = keySet {} u := by
    have f := congrArg (List.foldl (fun (s : Std.HashSet String) (k : ExtRefs.Key) =>
      s.insert k.val) {}) h
    simpa only [List.foldl_map,keySet] using f
  simp only [build,presence,e]

theorem interpret_build (bs : List Block) (w : References.Tape) :
    interpret (build bs w) =
      bs.map (resolveBlock (CM.inlines (References.collect {} w))) := by
  let r := References.collect {} w
  have f : Deferred.render (Deferred.present r) (ExtRefs.project id r) = CM.inlines r :=
    funext fun s => Deferred.render_eq _ r s (fun _ _ => rfl)
  simp only [interpret,build,presence_eq,List.map_map]
  apply List.map_congr_left
  intro b _
  rw [Function.comp_apply,eval_tree,f]

theorem interpret_parse (s : String) : interpret (parse s) = CM.parse s := by
  rw [parse,interpret_build,CM.parse,References.blocks_eq]

theorem parses_iff (s : String) (d : CM.Document) :
    CM.Parses s d ↔ interpret (parse s) = d := by
  rw [interpret_parse,CM.parses_iff,eq_comm]

theorem html_eq (s : String) : Html.render (interpret (parse s)) = CM.toHtml s :=
  congrArg Html.render (interpret_parse s)

end CM.Surface
