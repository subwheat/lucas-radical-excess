import Lean
import AtlasLean

open Lean

-- Lemme 5.7 pour X réel (fichier AtlasLean/RealX57.lean) : mêmes trois axiomes permis.
def requireStandardRealX57 (target : Name) : Elab.Command.CommandElabM Unit := do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in (← Lean.collectAxioms target) do
    unless allowed.contains ax do
      throwError "AUDIT57_FORBIDDEN {ax} in {target}"

#print axioms Atlas.RealX57.lemma_5_7
#print axioms Atlas.RealX57.mem_paperSetR
run_cmd requireStandardRealX57 ``Atlas.RealX57.lemma_5_7
run_cmd requireStandardRealX57 ``Atlas.RealX57.mem_paperSetR
run_cmd requireStandardRealX57 ``Atlas.RealX57.inBoxR_iff
run_cmd requireStandardRealX57 ``Atlas.RealX57.eligibleR_iff

-- L'énoncé, tel qu'il doit être lu :
#check @Atlas.RealX57.lemma_5_7
