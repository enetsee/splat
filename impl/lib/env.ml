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
end

module Ty_var = struct
  type bounds =
    { upper : Base.t list
    ; lower : Base.t list
    }

  type t = bounds Ty_var.Map.t

  let empty = Ty_var.Map.empty
  let find t row_param = Ty_var.Map.find t row_param
end

type t =
  { row_param : Row_param.t
  ; row_var : Row_var.t
  ; ty_var : Ty_var.t
  ; next_ty_var : int (* counter for minting fresh type variables *)
  }

(* Mint a fresh type variable, advancing the counter. *)
let fresh_ty_var (t : t) = t.next_ty_var, { t with next_ty_var = t.next_ty_var + 1 }
