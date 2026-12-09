(* Files are imported from a store, a directory with each file in it named
   by its hash: $MU_STORE, or else `store` beside the program *)
let store_dir beside =
  match Sys.getenv_opt "MU_STORE" with
  | Some dir -> dir
  | None -> Filename.concat beside "store"

let store dir hash =
  let path = Filename.concat dir (hash ^ ".mu") in
  if Sys.file_exists path then Some In_channel.(with_open_bin path input_all) else None

let main () =
  let cmd =
    match Sys.argv.(1) with
    | "-h"
    | "--help" -> `Usage
    | "-v"
    | "--version" -> `Version
    | "-"
    | "--" ->`Prog (In_channel.(input_all stdin), ".")
    | "-e"
    | "--eval" -> `Prog (Sys.argv.(2), ".")
    | "-s"
    | "--save" -> `Save Sys.argv.(2)
    | fname -> `Prog (In_channel.(with_open_bin fname input_all), Filename.dirname fname)
    | exception (Invalid_argument _) -> `Usage
  in
  match cmd with
  | `Usage ->
    let bin_name = Sys.argv.(0) in
    Printf.printf {|usage: %s [command]
Available commands are:
  -h or --help		Print this help text.
  -e or --eval 'code'	Parse, typecheck, and evaluate 'code'.
  -v or --version	Show version information.
  -s or --save 'filename'	Save file 'filename' in the store, and print its hash.
  - or --		Parse, typecheck, and evaluate code from stdin.
  'filename'		Parse, typecheck, and evaluate code from file 'filename'
Files are imported from $MU_STORE, or else the directory `store` beside the
program, where each is named by its hash, as `<hash>.mu`.
|} bin_name;
    0

  | `Version ->
    print_endline "Mu 0.0.0 alpha";
    0

  | `Save fname ->
    let text = In_channel.(with_open_bin fname input_all) in
    let hash = Bootstrap.hash_of text in
    let dir = store_dir (Filename.dirname fname) in
    if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
    Out_channel.(with_open_bin (Filename.concat dir (hash ^ ".mu")) (fun out -> output_string out text));
    print_endline hash;
    0

  | `Prog (code, beside) ->
    let store = store (store_dir beside) in
    match Result.bind (Bootstrap.load_prelude Prelude.source) (fun p -> Bootstrap.run ~store p code) with
    | Ok out -> print_endline out; 0
    | Error msg -> print_endline msg; 1

let () = exit (main ())
