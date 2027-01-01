import Flex.Audit2
import Flex.ClosureOriented
import Flex.ClosureText
import Flex.LocalDeterminism
import Flex.BoundaryExample
import Flex.BoundaryStationary
import Flex.ExactBackground
import Flex.AuditShock2
import Flex.AuditSecondBursts
import Flex.AuditSecondData
/-! Searches all declarations of the project for gaps. A declaration belongs to the project if its module begins with `Flex`;
its name does not matter, so private declarations and those that Lean makes itself are included. The list has a line

* `OPEN` for every declaration that uses `sorry` directly,
* `AXIOM` for every axiom that the project declares (this also covers `native_decide`),
* `OTHER AXIOM` for every declaration that uses directly an axiom different from `propext`, `Classical.choice`, `Quot.sound`,

and at the end a line `SCANNED` with the number of declarations and modules. If this is the only line, every theorem of the project
is proved from the three standard axioms of Lean alone. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (c : Name) : Name := match env.getModuleIdxFor? c with | some i => mods[i.toNat]! | none => `Flex.ThisFile
  let mut lines : Array String := #[]
  let mut n : Nat := 0
  let mut priv : Nat := 0
  for (c, i) in env.constants.toList do
    if (`Flex).isPrefixOf (modOf c) then
      n := n + 1
      if isPrivateName c then priv := priv + 1
      if let .axiomInfo _ := i then lines := lines.push s!"AXIOM {modOf c} {c}"
      let used := i.type.getUsedConstants ++ (match i.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
      if used.contains ``sorryAx then lines := lines.push s!"OPEN {modOf c} {c}"
      for k in used do
        if let some (.axiomInfo _) := env.find? k then
          unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains k do
            lines := lines.push s!"OTHER AXIOM {modOf c} {c} uses {k}"
  for l in lines.qsort (· < ·) do logInfo l
  let m := (mods.filter (`Flex).isPrefixOf).size
  logInfo s!"SCANNED {n} declarations, {priv} of them private, in {m} modules"
