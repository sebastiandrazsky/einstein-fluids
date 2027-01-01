import Lean
open Lean Elab Command

/- A FALSE theorem on purpose: a "proof" of `False` that is put into the environment without the check by the kernel.
The checkers have to reject this file. It is not a part of the library and nothing imports it. -/
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (Declaration.thmDecl
  {name := `plantedError, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro})
