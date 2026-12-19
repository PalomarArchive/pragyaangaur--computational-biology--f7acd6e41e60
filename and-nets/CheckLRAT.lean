module

public import Std.Tactic.BVDecide.LRAT.Checker
public import Std.Tactic.BVDecide.LRAT.Parser

@[expose] public section

open Std.Sat Std.Tactic.BVDecide.LRAT

/-- Read the line-oriented DIMACS clauses produced by cnf.py. -/
def loadCNF (path : System.FilePath) : IO (CNF Nat) := do
  let text ← IO.FS.readFile path
  let mut clauses : Array (CNF.Clause Nat) := #[]
  let mut expected : Option Nat := none
  let mut variableCount : Nat := 0
  for line in text.splitOn "\n" do
    let tokens := (line.splitOn " ").filter (· != "")
    match tokens with
    | [] => pure ()
    | "c" :: _ => pure ()
    | ["p", "cnf", vars, count] =>
      match vars.toNat?, count.toNat? with
      | some v, some c => variableCount := v; expected := some c
      | _, _ => throw (IO.userError "Invalid DIMACS header")
    | _ =>
      if expected.isNone then throw (IO.userError "Missing DIMACS header")
      let mut lits : List (Nat × Bool) := []
      let mut ended := false
      for token in tokens do
        let some i := token.toInt? | throw (IO.userError "Invalid DIMACS literal")
        if ended then throw (IO.userError "Literal after clause terminator")
        if i == 0 then ended := true
        else
          if i.natAbs > variableCount then throw (IO.userError "Variable exceeds header")
          lits := (i.natAbs - 1, i > 0) :: lits
      if !ended then throw (IO.userError "Missing clause terminator")
      clauses := clauses.push (CNF.Clause.ofLiterals lits.reverse)
  if expected != some clauses.size then throw (IO.userError "Clause count mismatch")
  return ⟨clauses⟩

def main (args : List String) : IO UInt32 := do
  match args with
  | [cnfPath, proofPath] =>
    let cnf ← loadCNF cnfPath
    let proof ← loadLRATProof proofPath
    if check proof cnf then
      IO.println s!"LRAT certificate verified ({cnf.clauses.size} clauses, {proof.size} actions)"
      return 0
    else
      IO.eprintln "LRAT verification failed"
      return 1
  | _ =>
    IO.eprintln "Usage: lean --run CheckLRAT.lean FILE.cnf FILE.lrat"
    return 2
