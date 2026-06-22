open StdLabels
open Repr

type atom =
  | Subtype_base of
      { sub : Base.t
      ; super : Base.t
      }
  | Subrow of
      { sub : Row.t
      ; super : Row.t
      }
  | Subfield of
      { label : Label.t option
      ; sub : Field_desc.t
      ; super : Field_desc.t
      }

type t =
  | Atom of atom
  | Disj of
      { failed : atom list
      ; props : t list
      }
  | Conj of t list

let is_subtype_base ~sub ~super = Subtype_base { sub; super }
let is_subrow ~sub ~super = Subrow { sub; super }
let is_subfield label ~sub ~super = Subfield { label; sub; super }
let valid = Conj []
let invalid atom = Disj { failed = [ atom ]; props = [] }

let is_invalid t =
  match t with
  | Disj { props = []; _ } -> true
  | _ -> false
;;

let is_valid t =
  match t with
  | Conj [] -> true
  | _ -> false
;;

let conj t1 t2 = if is_valid t1 then t2 else if is_valid t2 then t1 else Conj [ t1; t2 ]
let conjs props = List.fold_left props ~init:valid ~f:conj

let disj t1 t2 =
  if is_valid t1
  then t1
  else if is_valid t2
  then t2
  else (
    match t1, t2 with
    | (Atom _ | Conj _), (Atom _ | Conj _) -> Disj { failed = []; props = [ t1; t2 ] }
    | Disj { failed = f1; props = p1 }, Disj { failed = f2; props = p2 } ->
      Disj { failed = f1 @ f2; props = p1 @ p2 }
    | Disj { failed; props }, _ -> Disj { failed; props = t2 :: props }
    | _, Disj { failed; props } -> Disj { failed; props = t1 :: props })
;;
