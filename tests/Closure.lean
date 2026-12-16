import SignedWiener
import Lean
open Lean
run_cmd do
  let env ← getEnv
  match env.find? ``SignedWiener.problem1Solved with
  | some (.thmInfo info) =>
    unless info.levelParams.isEmpty && info.type == mkConst ``SignedWiener.Problem1 do
      throwError "Unexpected theorem type"
  | _ => throwError "Missing theorem"
  IO.println "TYPE SignedWiener.problem1Solved : SignedWiener.Problem1"
  let (_, st) := ((CollectAxioms.collect ``SignedWiener.problem1Solved).run env).run {}
  for name in st.visited.toList do
    IO.println s!"DEP {name}"
  IO.println s!"AXIOMS {st.axioms}"
