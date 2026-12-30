import Constitution
open V2 V2.Cases
def main : IO Unit := do
  IO.println "id\tcase\tcomputed\texpected"
  for (s,i) in casesV2.zipIdx do
    let labels := fun (xs : List Cue) => String.intercalate "," (xs.map Cue.label)
    IO.println s!"{i+1}\t{s.name}\t{labels (grounds s.query)}\t{labels s.expected}"
