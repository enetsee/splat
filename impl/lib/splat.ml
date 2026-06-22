open StdLabels
open Repr

(* == Row helpers =========================================================== *)

module Row_help = struct
  (* The [field_bounds] a row parameter at [label] under [fld_assignments] *)
  let field_bounds
        (row_param : Row_param.t)
        (label : Label.t option)
        (fld_assignment : Field_desc.t Row_param.Map.t)
        (env : Env.t)
    =
    let Env.Row_param.{ lower; upper } = Env.Row_param.find row_param env.row_param in
    let row_lower = Row.proj lower label fld_assignment
    and row_upper = Row.proj upper label fld_assignment in
    row_lower, row_upper
  ;;

  let corner_assignments
        (row_params_topo : Row_param.t list)
        (lbl : Label.t option)
        (env : Env.t)
    =
    let rec aux row_params fld_assignment =
      match row_params with
      | [] -> [ fld_assignment ]
      | row_param :: row_params ->
        let corners =
          let lower, upper = field_bounds row_param lbl fld_assignment env in
          Field_desc.corners ~lower ~upper
        in
        List.concat_map corners ~f:(fun fld_desc ->
          let fld_assignment = Row_param.Map.add row_param fld_desc fld_assignment in
          aux row_params fld_assignment)
    in
    aux row_params_topo Row_param.Map.empty
  ;;

  type masking =
    | Masked
    | Unmasked
    | Unknown

  (** At a given [label] and [fld_assignment], within a given [row] we can 
      determine a [row_param] is: 
      - [Masked] (cannot contribute to field requiredness or type) if at 
        any row parameter to it's right that label must appear as [Req] i.e. is
        [Req] in the upper bound
      - [Unmasked] (must contribute to field requiredness and type) if at
        all row parameters to it's right that lavelmust appear as [Opt] i.e. is
        [Opt] in the lower bound
      - [Unknown] (may contribute to field requiredness or type) if neither of
        the previous conditions hold
      *)
  let masking_of_splat
        Row.Splat.{ elems }
        (label : Label.t option)
        (row_param : Row_param.t)
        (fld_assignment : Field_desc.t Row_param.Map.t)
        (env : Env.t)
    : masking
    =
    let rec aux rev_elems acc =
      match rev_elems with
      | [] ->
        (* The row parameter doesn't occur in this row so another condition
           will already apply. To be safe, return the most pessimistic answer *)
        Unknown
      | Row.Splat_elem.Rigid r :: _ when Row_param.equal row_param r ->
        (* We reached the target row parameter without encountering a masking
           row paramter so it must be unmasked or unknown which we have 
           accumulated in [acc]*)
        acc
      | Rigid r :: rest ->
        let lower, upper = field_bounds row_param label fld_assignment env in
        if Field_desc.is_req upper
        then
          (* Given well-formed bounds, if the _upper_ bound is [Req]  the
             the field will always occur as required in this row parameter 
             and therefore mask our target row parameter *)
          Masked
        else if Field_desc.is_req lower
        then
          (* Given well-formed bounds, if the _lower_ bound is [Req] but the
             upper isn't then we don't know whether the target row param is 
             masked or not *)
          aux rest Unknown
        else
          (* Both upper and lower bound occur as [Opt] so if all other row
             parameters do too then our target row parameter is unmasked *)
          aux rest acc
      | _ :: rest ->
        (* This analysis is only performed on 'live' row parameters, i.e. those 
          which occur to the right of all known fields with requiredness [Req]
          so we already know that the simple row is always [Opt] at this label *)
        aux rest acc
    in
    aux (List.rev elems) Unmasked
  ;;

  let masking_of
        (row : Row.t)
        (label : Label.t option)
        (row_param : Row_param.t)
        (fld_assignment : Field_desc.t Row_param.Map.t)
        (env : Env.t)
    =
    match row with
    | Row.Row_splat splat -> masking_of_splat splat label row_param fld_assignment env
    | Row.Row_simple _ ->
      (* The row parameter cannot occur in a simple row so another condition
       will already apply. To be safe, return the most pessimistic answer *)
      Unknown
  ;;
end

(* == Base types ============================================================ *)
let rec subtype_base ~(sub : Base.t) ~(super : Base.t) (env : Env.t) : Env.t * Prop.t =
  match sub, super with
  (* -- Bottom -------------------------------------------------------------- *)
  | Bottom, (Bottom | Top | Union _ | Prim _ | Shape _ | Flex _) -> env, Prop.valid
  | (Top | Union _ | Prim _ | Shape _ | Flex _), Bottom ->
    env, Prop.(invalid (is_subtype_base ~sub ~super))
  (* -- Top ----------------------------------------------------------------- *)
  | (Top | Union _ | Prim _ | Shape _ | Flex _), Top -> env, Prop.valid
  | Top, (Union _ | Prim _ | Shape _ | Flex _) ->
    env, Prop.(invalid (is_subtype_base ~sub ~super))
  (* -- Flex ---------------------------------------------------------------- *)
  | Flex _, (Prim _ | Shape _ | Flex _ | Union _) | (Prim _ | Shape _ | Union _), Flex _
    -> env, Prop.(Atom (is_subtype_base ~sub ~super))
  (* -- Union --------------------------------------------------------------- *)
  | Union (sub1, sub2), (Prim _ | Shape _ | Union _) ->
    let env, prop = subtype_base ~sub:sub1 ~super env in
    if Prop.is_invalid prop then env, prop else subtype_base ~sub:sub2 ~super env
  | (Prim _ | Shape _), Union (super1, super2) ->
    let env, prop1 = subtype_base ~sub ~super:super1 env in
    let env, prop2 = subtype_base ~sub ~super:super2 env in
    let prop = Prop.disj prop1 prop2 in
    env, prop
  (* -- Prim ---------------------------------------------------------------- *)
  | Prim p1, Prim p2 ->
    if Prim.equal p1 p2
    then env, Prop.valid
    else env, Prop.(invalid (is_subtype_base ~sub ~super))
  | Prim _, Shape _ | Shape _, Prim _ -> env, Prop.(invalid (is_subtype_base ~sub ~super))
  (* -- Shape --------------------------------------------------------------- *)
  | Shape sub, Shape super -> subrow ~sub ~super env

(* == Rows ================================================================== *)
and subrow ~(sub : Row.t) ~(super : Row.t) (env : Env.t) : Env.t * Prop.t =
  match sub, super with
  (* -- Simple rows --------------------------------------------------------- *)
  | Row.Row_simple sub, Row.Row_simple super -> subrow_simple ~sub ~super env
  | Row_simple _, Row_splat _ | Row_splat _, Row_simple _ | Row_splat _, Row_splat _ ->
    let sub_row_vars = Row.topo_row_vars sub
    and super_row_vars = Row.topo_row_vars super in
    let sub_has_row_var = not (List.is_empty sub_row_vars)
    and super_has_row_var = not (List.is_empty super_row_vars) in
    if sub_has_row_var && super_has_row_var
    then subrow_infer_sub_super ~sub ~sub_row_vars ~super ~super_row_vars env
    else if sub_has_row_var
    then subrow_infer_sub ~sub sub_row_vars ~super env
    else if super_has_row_var
    then subrow_infer_super ~sub ~super super_row_vars env
    else subrow_splat ~sub ~super env

(* == Rows splats =========================================================== *)

(** Subrow proposition with splats on one or both sides. Decompose into 
    per-field sub-field propositions. See [subrow_splat_at] for the gory 
    details *)
and subrow_splat ~(sub : Row.t) ~(super : Row.t) (env : Env.t) : Env.t * Prop.t =
  let rec loop labels acc env =
    match labels with
    | [] -> env, Prop.conjs acc
    | label :: labels ->
      let env, prop = subrow_splat_at label ~sub ~super env in
      if Prop.is_invalid prop then env, prop else loop labels (prop :: acc) env
  in
  let labels =
    None
    :: (List.map ~f:Option.some
        @@ Label.Set.elements
        @@ Label.Set.union (Row.label_set sub) (Row.label_set super))
  in
  loop labels [] env

(** This is the tricky case: we can't just take row parameters to their bounds  
    since they can co-occur or be dependent on one another in both sub- and 
    super-row. In the general case we have to show that the proposition holds
    for simultaneous assignments across all row parameters with each row 
    parameter having up to 4 extremal assignements, 2 for each lattice in the
    product. This is co-assignment exponential in the number or row parameters 
    but there are a few things in our favor:

    1) There aren't generally many row parameters and the bad cases will usually
      be minimized under the 'sole splat' condition 

    2) We don't have to consider _all_ row parameters, only those which are
      'live' at the current label i.e. only those which occur to the right
      of any [Req] field in a simple row. Those that are to the left of such
      a field in both rows cannot participate in its type

    3) For 'live' row parameters which are 'free', we can often do better than 
      the 4 extremal assignments. Here 'free' means that it doesn't occur in
      the bounds of any other live row parameter and therefore it's assignment
      doesn't affect the assignement of any other row parameter. We can consider
      only one assignment for these row parameters in the following cases:

      i)  If a free row parameter occurs in only the sub- or super-row then
          we only need to consider its upper- or lower-bound assignment.

      ii) If a free row parameter occurs in both sub- and super-rows but will
          always be masked by the assignement of another row parameter to its
          right in the sub-row we need only consider its upper-bound assignment

      iii) If a free row parameter occurs in both sub- and super-rows but will
          always be masked by the assignement of another row parameter to its
          right in the super-row we need only consider its lower-bound assignment

      iv) If a free row parameter occurs in both sub- and super-rows, will
        always have requiredness [Opt] in its assignment and can never be masked
        by any row parameter to its right (i.e. all assignments of rightward
        row parameters will have requiredness [Opt]) then we need only consider
        its lower-bound assignment. This is because in this case we known
        that the fields requiredness doesn't enter into the subfield decision,
        only it's type. At this point after the other conditions are applied
        we will have a subtype proposition of the form  
        ```
        (U | t) <: (V | t)
        ```
        where `U` and `V` are the types of all other fields contributing 
        to the merged field type and `t` is the type of the field in question.
        Because our field is free, we can pick a single assignment but it
        has to be the lower-bound i.e. the type that increases the right
        hand side of the inequality the least. 
          
*)
and subrow_splat_at label ~(sub : Row.t) ~(super : Row.t) (env : Env.t) : Env.t * Prop.t =
  (* At a given label, only these row parameters occuring to the right of a [Req] 
  field can impact the subfield decision so can restrict the enumeration to
  just those. *)
  let live_sub = Row_param.Set.of_list (Row.live_row_params_at sub label)
  and live_super = Row_param.Set.of_list (Row.live_row_params_at super label) in
  (* Topologically sort the row parameters so that later parameters only depend 
     on earlier ones for which we have an assignment (see [loop_params], below) *)
  let row_params_topo =
    let live =
      Env.Row_param.closure env.row_param (Row_param.Set.union live_sub live_super)
    in
    Env.Row_param.topo env.row_param live
  in
  (* Those row parameters which appear in the bounds of another row parameter
     are depended on by those parameters for their assignments *)
  let depended_on : Row_param.Set.t =
    List.fold_left row_params_topo ~init:Row_param.Set.empty ~f:(fun acc row_param ->
      let delta = Env.Row_param.row_params_in_bounds env.row_param row_param in
      Row_param.Set.(union acc @@ of_list delta))
  in
  (* Apply conditions i-iv (above) to minimize the number of assignments we need 
     to check per row parameter *)
  let corners_for row_param fld_assignment =
    let lower, upper = Row_help.field_bounds row_param label fld_assignment env in
    let is_free = not (Row_param.Set.mem row_param depended_on)
    and in_sub = Row_param.Set.mem row_param live_sub
    and in_super = Row_param.Set.mem row_param live_super in
    if is_free && in_sub && not in_super
    then [ upper ]
    else if is_free && (not in_sub) && in_super
    then [ lower ]
    else if is_free && in_sub && in_super
    then (
      let masking_sub = Row_help.(masking_of sub label row_param fld_assignment env)
      and masking_super =
        Row_help.(masking_of super label row_param fld_assignment env)
      in
      match masking_sub, masking_super with
      | Masked, _ -> [ lower ]
      | _, Masked -> [ upper ]
      | _, Unmasked when Field_desc.is_opt lower -> [ lower ]
      | _ -> Field_desc.corners ~lower ~upper)
    else Field_desc.corners ~lower ~upper
  in
  (* Loop over the row parameters in topological order; given the field assignments 
     it depends on, loop over each assignment and ensure the subfield proposition
     holds at each one *)
  let rec loop_params row_params fld_assignment env =
    match row_params with
    | row_param :: row_params ->
      let assignments = corners_for row_param fld_assignment in
      loop_assignments row_param assignments row_params fld_assignment [] env
    | _ ->
      (* We have a complete field assigment so we can project at the current
         label for the subfield proposition *)
      let sub = Row.proj sub label fld_assignment
      and super = Row.proj super label fld_assignment in
      subfield label ~sub ~super env
  and loop_assignments row_param assigments row_params fld_assignment acc env =
    match assigments with
    | [] -> env, Prop.conjs acc
    | assigment :: assigments ->
      let env, prop =
        let fld_assignment = Row_param.Map.add row_param assigment fld_assignment in
        loop_params row_params fld_assignment env
      in
      if Prop.is_invalid prop
      then env, prop
      else
        loop_assignments row_param assigments row_params fld_assignment (prop :: acc) env
  in
  loop_params row_params_topo Row_param.Map.empty env

(* == Rows with row variables =============================================== *)

(* -- Row variables in sub-row only ----------------------------------------- *)

and subrow_infer_sub
      ~(sub : Row.t)
      (sub_row_vars : Row_var.t list)
      ~(super : Row.t)
      (env : Env.t)
  : Env.t * Prop.t
  =
  let rec loop row_vars acc env =
    match sub_row_vars with
    | [] -> env, Prop.conjs acc 
    | row_var::row_vars -> (
      match Row.partition_at_var sub row_var with
      | None -> 
        (* This shouldn't happen *)
        loop row_vars acc env
      | Some part -> 
        let env, prop = subrow_infer_sub_part row_var part super env in
        if Prop.is_invalid prop then (env , prop)
        else loop row_vars (prop::acc) env
    )
      in
      loop sub_row_vars [] env

(** 
  Row var on the sub side only — |pre, ?ρ, post| <: S
  Produce an upper bound on ?ρ (the biggest row it can be — contravariant). 
  This case is principal (unique greatest), so one bound suffices, no field variable.

  - Work per label, enumerating the rigid-bound corners.
  - post sits to ?ρ's right: if post requires the field there (Req), 
    it overwrites ?ρ → ?ρ is free at that label; emit a ground check 
    post <: S and stop.
  - Otherwise ?ρ contributes. Its requiredness is Opt by default (the biggest), 
    forced to Req only when S requires the field and pre doesn't already supply it.
  - Its type is capped by S: emit ?ρ.ty <: S.ty (a fresh ?t via ATyUpper), plus 
    ground checks that pre.ty and post.ty are also <: S.ty (they're in the merge too).
  - Emit one atom: ARowUpper(?ρ, { per-label fresh-?t fields }).
*)
and subrow_infer_sub_part row_var (sub_pre, sub_post) (super : Row.t) (env : Env.t)
  : Env.t * Prop.t
  =
  failwith ""

(* -- Row variables in super-row only --------------------------------------- *)
and subrow_infer_super
      ~(sub : Row.t)
      ~(super : Row.t)
      (super_row_vars : Row_var.t list)
      (env : Env.t)
  : Env.t * Prop.t
  =
  env, Prop.(invalid (is_subrow ~sub ~super))

(* -- Row variables in both sub- and super-row ------------------------------ *)
and subrow_infer_sub_super
      ~(sub : Row.t)
      ~(sub_row_vars : Row_var.t list)
      ~(super : Row.t)
      ~(super_row_vars : Row_var.t list)
      (env : Env.t)
  : Env.t * Prop.t
  =
  env, Prop.(invalid (is_subrow ~sub ~super))

(* == Simple rows =========================================================== *)

and subrow_simple ~(sub : Row.Simple.t) ~(super : Row.Simple.t) (env : Env.t)
  : Env.t * Prop.t
  =
  let labels =
    let labels_sub = Row.Simple.label_set sub
    and labels_super = Row.Simple.label_set super in
    let known = Label.Set.(elements @@ union labels_sub labels_super) in
    None :: List.map known ~f:Option.some
  in
  subrow_simple_help labels ~sub ~super [] env

and subrow_simple_help
      labels
      ~(sub : Row.Simple.t)
      ~(super : Row.Simple.t)
      (acc : Prop.t list)
      (env : Env.t)
  : Env.t * Prop.t
  =
  match labels with
  | label :: labels ->
    let env, prop =
      let sub = Row.Simple.proj sub label
      and super = Row.Simple.proj super label in
      subfield label ~sub ~super env
    in
    if Prop.is_invalid prop
    then env, prop
    else subrow_simple_help labels ~sub ~super (prop :: acc) env
  | [] -> env, Prop.conjs acc

(* == Field descriptors ===================================================== *)

(* Since fields descriptors are a product of two lattices, we need both
   the sub field requiredness to be less-than-or-equal to the super field 
   requiredness and the sub field type to be  *)
and subfield label ~(sub : Field_desc.t) ~(super : Field_desc.t) (env : Env.t)
  : Env.t * Prop.t
  =
  if Field_req.lteq sub.req super.req
  then env, Prop.(invalid (is_subfield label ~sub ~super))
  else subtype_base ~sub:sub.base ~super:super.base env
;;

(* The two branches. Take one super constraint where the sub needs a field and a neighbour already supplies it:

{a: req Nat}  <:  | {a: req Nat},  ?ρ,  {} |
   (sub needs a:Nat)   (pre supplies a:Nat)

?ρ has two different minimal ways to make this hold:
- req branch: ?ρ.a = req Nat — ?ρ supplies a:Nat itself (it masks pre and re-provides Nat).
- opt branch: ?ρ.a = opt Bot — ?ρ contributes nothing; pre's req Nat already does the job.

Both satisfy it, and neither is below the other (req Nat vs opt Bot are incomparable). So the lower bound for this one constraint genuinely has two answers.

"Commit per-obligation" means: when we process this constraint by itself, we pick one branch — we chose req — write down req Nat as the bound, and forget opt Bot ever existed.

Why that loses. Now suppose the same ?ρ shows up in a second constraint:

{a: opt Bot}  <:  | {a: opt Bot},  ?ρ,  {} |

Here the sub only optionally has a, so the merged super must stay Opt (because opt ⋪ req). That forces ?ρ.a to be opt — req is not allowed here. Its bound is opt Bot.

Solving a covariant ?ρ = join its lower bounds. With the committed bounds:

req Nat   ⊔   opt Bot   =   opt Nat        ← we infer ?ρ.a = opt Nat

But the true smallest ?ρ.a that satisfies both is opt Bot:
- constraint 1: opt Bot works (lean on pre's req Nat),
- constraint 2: opt Bot works trivially.

opt Bot < opt Nat, so we overshot — we carried the Nat from constraint 1's req branch into the join, even though constraint 2 forced us into the opt world where constraint 1's opt branch (opt Bot, leaning on pre) was the right one all along. We'd already thrown that branch away.

"Keep both branches" means: record constraint 1's bound as the disjunction (req Nat) OR (opt Bot), and don't decide which until all constraints are in. Then when constraint 2 forces opt, you pick constraint 1's opt Bot branch, and the join is:

opt Bot   ⊔   opt Bot   =   opt Bot        ← the true minimum

Why it matters. opt Nat is more specific than opt Bot (it claims the field is Nat). If ?ρ later flows somewhere that needs the smaller opt Bot, the over-specific opt Nat would wrongly fail to match — a program that should typecheck gets rejected. That's the completeness gap: still sound (opt Nat is a real solution), just not the most general one.

So "commit" trades principality for simplicity (one bound per constraint, plain joins); "keep both branches" preserves principality at the cost of carrying disjunctions through the solver until the polarity/other constraints resolve which branch survives. *)

(* Why don't we just record both lower bounds then?

You can — and it works. Keep constraint 1's bound as the disjunction (req Nat <: ?ρ) ∨ (opt Bot <: ?ρ); when constraint 2 forces opt, you pick the opt Bot branch and get the minimal answer. So recording both is the principled fix. The reason it isn't free comes in three steps.

1. The two branches can't be fused into a single bound. You might hope to replace "≥ req Nat OR ≥ opt Bot" with one lower bound L. But there isn't one. The set of ?ρ satisfying either is

{ opt-anything }  ∪  { req X : Nat ⊆ X }

and that's genuinely not "everything ≥ some single row." The only natural candidate — the meet of req Nat and opt Bot, which is req Bot — is too weak: req Bot itself satisfies neither constraint, so req Bot <: ?ρ would wrongly admit it. So "both" has to stay a literal disjunction, not a merged bound.

2. A disjunction is cheap for one variable, but it doesn't stay isolated. For ?ρ alone it's actually small: the branch is really just one bit per label — can ?ρ still be req here? — which stays yes until some constraint with an Opt sub-field forces opt. So you track, per label, "req still allowed?" plus the two type-joins, and pick at the end. Linear, fine. The trouble starts when ?ρ flows into another constraint: that constraint now sees a disjunctive ?ρ, so it splits too. If three or four variables each carry a 2-way disjunction and they interact, the solver is suddenly working through a cross-product of cases. Simple bounds compose by a single join; disjunctive bounds compose by case-splitting, and that's where it can blow up.

3. The usual escape doesn't apply cleanly here. Systems like MLsub dodge all this by enriching the type algebra — adding union/intersection types — so that "either of two things" becomes one expressible type and the disjunction collapses back into a single bound. But here the two branches differ in requiredness (req vs opt), and there's no "union of requirednesses" to write req Nat OR opt Bot as one field. So you'd have to invent that machinery (e.g. a requiredness variable) to make the branches fuse — otherwise the disjunction is irreducible.

So the real menu is:

- commit per obligation → simple (one bound, plain joins), sound, ~4% less principal;
- record both → fully principal, but you carry disjunctions that propagate and can case-split across variables;
- enrich the algebra so the branches fuse into one bound → principal and no disjunctions, but needs new constructs (and requiredness is the awkward axis to add a union for). *)

(* 1) Row var on the sub side only — |pre, ?ρ, post| <: S

Produce an upper bound on ?ρ (the biggest row it can be — contravariant). This case is principal (unique greatest), so one bound suffices, no choices.

- Work per label, enumerating the rigid-bound corners.
- post sits to ?ρ's right: if post requires the field there (Req), it overwrites ?ρ → ?ρ is free at that label; emit a ground check post <: S and stop.
- Otherwise ?ρ contributes. Its requiredness is Opt by default (the biggest), forced to Req only when S requires the field and pre doesn't already supply it.
- Its type is capped by S: emit ?ρ.ty <: S.ty (a fresh ?t via ATyUpper), plus ground checks that pre.ty and post.ty are also <: S.ty (they're in the merge too).
- Emit one atom: ARowUpper(?ρ, { per-label fresh-?t fields }).

2) Row var on the super side only — D <: |pre, ?ρ, post|

Produce a lower bound on ?ρ (the smallest — covariant). Committed single branch; sound, requiredness folds correctly across multiple bounds by joining, ~4% type over-demand in mixed cases (the principal fix is the punted keep-both).

- Per label, per corner.
- post Req overwrites ?ρ → free; emit ground check D <: post.
- Otherwise ?ρ contributes. Requiredness mirrors D: Req where D is Req, Opt where D is Opt. (Infeasible — GFalse — if D is Opt but pre is Req, since that forces the merge Req and Opt ⋪ Req.)
- Type: dispatch the obligation D.ty <: (merged type) to subtype as D.ty <: (pre.ty if ?ρ is Opt) ∪ ?t ∪ post.ty. subtype decomposes it and pins ?t's lower bound to exactly the part of D.ty the neighbours don't already cover.
- Emit one atom: ARowLower(?ρ, { per-label fresh-?t fields }). 

Case 3 — row var on both sides: |pre1, ?ρ1, post1| <: |pre2, ?ρ2, post2|

The whole idea: it's not a special construction — it's case 1 (upper-bound ?ρ1) and case 2 (lower-bound ?ρ2) run together, per label, where each var's counterpart is the other side's merge (which still contains the other var, now as a fresh type variable). The coupling that the old row-level decomposition threw away is recovered as ordinary ?t1/?t2 type constraints.

Setup
- Reduce each side to its rightmost flex; split pre1/post1 around ?ρ1 and pre2/post2 around ?ρ2.
- Work per label l, per rigid corner.

Per label l:
1. Fresh type var for each side's field: ?ρ1.l = F1(?t1), ?ρ2.l = F2(?t2) (the per-label pieces of ?ρ1's upper bound and ?ρ2's lower bound).
2. Requiredness F1, F2 (the one coupled bit):
  - F1 (?ρ1, upper) = Opt unless forced Req — forced when the RHS merge requires the field and the LHS neighbours don't supply it (needed for soundness: an Opt ?ρ1 there would let the merge be Opt and fail a Req super demand).
  - F2 (?ρ2, lower) = mirror the LHS requiredness.
  - These depend on each other, but it resolves without iteration: with pre1/post1/pre2/post2 concrete, F1 = ¬(pre1 Req) ∧ (post1 Req ∨ pre2 Req ∨ post2 Req), then F2 = (pre1 Req ∨ F1 ∨ post1 Req). (It's the least fixpoint of two monotone one-bit equations.)
3. Form the two merged fields symbolically (concrete requiredness, flex type): LHS = merge(pre1.l, F1?t1, post1.l), RHS = merge(pre2.l, F2?t2, post2.l).
4. Dispatch subfield(LHS, RHS) to the engine's existing subfield/subtype. It splits into the ground requiredness check + the type subtyping (… ∪ ?t1) <: (… ∪ ?t2), which couples ?t1 and ?t2 through the ordinary type atoms (e.g. ATyUpper(?t1, … ?t2 …)).
5. Masking: a Req in post1 overwrites ?ρ1 (free there, ground check … <: RHS); a Req in post2 overwrites ?ρ2 (free there, top).

Emit: ARowUpper(?ρ1, {l: F1?t1}) + ARowLower(?ρ2, {l: F2?t2}) + the per-label coupling goals from step 4.



*)
