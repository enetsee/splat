open StdLabels
open Repr

module Row_param = struct
  type bounds =
    { upper : Row.t
    ; lower : Row.t
    }

  type t = bounds Row_param.Map.t

  let empty = Row_param.Map.empty
  let find t row_param = Row_param.Map.find t row_param
  let add t row_param ~upper ~lower = Row_param.Map.add row_param { upper; lower } t
  let remove t row_param = Row_param.Map.remove row_param t

  let row_params_in_bounds t row_param =
    let { upper; lower } = Row_param.Map.find row_param t in
    Row_param.Set.elements
    @@ Row_param.Set.union Row.(row_param_set upper) Row.(row_param_set lower)
  ;;

  let closure t row_params =
    let rec aux worklist acc =
      match worklist with
      | [] -> acc
      | next :: rest when Row_param.Set.mem next acc -> aux rest acc
      | next :: rest ->
        let delta = row_params_in_bounds t next in
        aux (delta @ rest) (Row_param.Set.add next acc)
    in
    aux [] row_params
  ;;

  let topo t row_params =
    let deps row_param =
      List.filter
        ~f:(fun p -> Row_param.Set.mem p row_params)
        (row_params_in_bounds t row_param)
    in
    let rec aux row_param order stack =
      if
        List.exists ~f:(Row_param.equal row_param) order
        || List.exists ~f:(Row_param.equal row_param) stack
      then order
      else (
        let order =
          List.fold_left (deps row_param) ~init:order ~f:(fun order dep ->
            aux dep order (row_param :: stack))
        in
        if List.exists ~f:(Row_param.equal row_param) order
        then order
        else order @ [ row_param ])
    in
    Row_param.Set.fold (fun row_param acc -> aux row_param acc []) row_params []
  ;;
end

module Row_var = struct
  type bounds =
    { upper : Row.t list
    ; lower : Row.t list
    }

  type t = bounds Row_var.Map.t

  let empty = Row_var.Map.empty
  let find t row_param = Row_var.Map.find t row_param
  let find_opt key t = Row_var.Map.find_opt key t
  let equal = Row_var.equal

  let get key t =
    Option.value (Row_var.Map.find_opt key t) ~default:{ upper = []; lower = [] }
  ;;

  let uppers key t = (get key t).upper
  let lowers key t = (get key t).lower

  (* Append a bound to the variable's upper/lower list; report whether it was new. *)
  let add_upper key bound t =
    let b = get key t in
    if List.mem bound ~set:b.upper
    then t, false
    else Row_var.Map.add key { b with upper = bound :: b.upper } t, true
  ;;

  let add_lower key bound t =
    let b = get key t in
    if List.mem bound ~set:b.lower
    then t, false
    else Row_var.Map.add key { b with lower = bound :: b.lower } t, true
  ;;
end

module Ty_var = struct
  type bounds =
    { upper : Base.t list
    ; lower : Base.t list
    }

  type t = bounds Ty_var.Map.t

  let empty = Ty_var.Map.empty
  let find t row_param = Ty_var.Map.find t row_param
  let find_opt key t = Ty_var.Map.find_opt key t

  let get key t =
    Option.value (Ty_var.Map.find_opt key t) ~default:{ upper = []; lower = [] }
  ;;

  let uppers key t = (get key t).upper
  let lowers key t = (get key t).lower

  (* Append a bound to the variable's upper/lower list; report whether it was new. *)
  let add_upper key bound t =
    let b = get key t in
    if List.mem bound ~set:b.upper
    then t, false
    else Ty_var.Map.add key { b with upper = bound :: b.upper } t, true
  ;;

  let add_lower key bound t =
    let b = get key t in
    if List.mem bound ~set:b.lower
    then t, false
    else Ty_var.Map.add key { b with lower = bound :: b.lower } t, true
  ;;
end

type t =
  { row_param : Row_param.t
  ; row_var : Row_var.t
  ; ty_var : Ty_var.t
  ; next_ty_var : int (* counter for minting fresh type variables *)
  }

(* Mint a fresh type variable, advancing the counter. *)
let fresh_ty_var (t : t) = t.next_ty_var, { t with next_ty_var = t.next_ty_var + 1 }

(* == Solving: a variable's current solution + recursive substitution =========
   The CURRENT solution of a flex variable is read ONLY from its bounds recorded in
   [env] — i.e. constraints that have already been DISCHARGED into the environment.
   We never read undischarged [Prop] atoms: those aren't known valid until their
   transitively-implied propositions are checked.  A variable with no recorded bound
   therefore reads as unsolved — a row var resolves to the empty row (the merge
   identity), a type var is left as itself — which is exactly the safe fallback.

   Bounds are resolveed before being combined, so [Row.meet]/[join] (and [Base.meet]/
   [join]) only ever see ground rows/types.  N.B. termination relies on the bound
   graph being acyclic (topologically eliminated before solving). *)
let rec solve_row_var (env : t) v : Row.t =
  match Row_var.find_opt v env.row_var with
  | None -> Row.empty
  | Some Row_var.{ upper; lower } ->
    (match lower, upper with
     | _ :: _, _ ->
       (* lower-bounded (covariant): join of the lowers *)
       List.fold_left lower ~init:Row.bot ~f:(fun acc r ->
         Row.join acc (resolve_row env r))
     | [], _ :: _ ->
       (* upper-bounded (contravariant): meet of the uppers *)
       List.fold_left upper ~init:Row.top ~f:(fun acc r ->
         Row.meet acc (resolve_row env r))
     | [], [] -> Row.empty)

and solve_ty_var (env : t) v : Base.t =
  match Ty_var.find_opt v env.ty_var with
  | None -> Base.flex v
  | Some Ty_var.{ upper; lower } ->
    (match lower, upper with
     | _ :: _, _ ->
       List.fold_left lower ~init:Base.bot ~f:(fun acc b ->
         Base.join acc (resolve_base env b))
     | [], _ :: _ ->
       List.fold_left upper ~init:Base.top ~f:(fun acc b ->
         Base.meet acc (resolve_base env b))
     | [], [] -> Base.flex v)

(* Recursively substitute every flex variable by its current solution.  [except]
   leaves one row variable untouched — the one currently being solved. *)
and resolve_row ?except (env : t) (r : Row.t) : Row.t =
  match r with
  | Row.Row_simple s -> Row.canon (Row.Row_simple (resolve_simple ?except env s))
  | Row.Row_splat { elems } ->
    Row.canon (Row.splat (List.concat_map elems ~f:(fun e -> resolve_elem ?except env e)))

and resolve_elem ?except (env : t) (e : Row.Splat_elem.t) : Row.Splat_elem.t list =
  match e with
  | Row.Splat_elem.Simple s -> [ Row.Splat_elem.Simple (resolve_simple ?except env s) ]
  | Row.Splat_elem.Rigid _ -> [ e ]
  | Row.Splat_elem.Flex v ->
    (match except with
     | Some keep when Row_var.equal v keep -> [ e ]
     | _ ->
       (match solve_row_var env v with
        | Row.Row_simple s -> [ Row.Splat_elem.Simple s ]
        | Row.Row_splat { elems } -> elems))

and resolve_simple ?except (env : t) (s : Row.Simple.t) : Row.Simple.t =
  Row.Simple.
    { known = Label.Map.map (fun fd -> resolve_field ?except env fd) s.known
    ; unknown = resolve_field ?except env s.unknown
    }

and resolve_field ?except (env : t) (fd : Field_desc.t) : Field_desc.t =
  { fd with base = resolve_base ?except env fd.base }

and resolve_base ?except (env : t) (b : Base.t) : Base.t =
  match b with
  | Base.Top | Base.Bottom | Base.Prim _ -> b
  | Base.Union (a, c) ->
    Base.union (resolve_base ?except env a) (resolve_base ?except env c)
  | Base.Shape r -> Base.shape (resolve_row ?except env r)
  | Base.Flex v -> solve_ty_var env v
;;
