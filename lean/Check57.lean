import Lean
import AtlasLean

open Lean

-- L'import de la racine doit suffire pour accéder aux deux résultats.
#print axioms Atlas.ProductLemmaFinal.lemma_5_7_rank
#print axioms Atlas.Audit57.arithmeticBound

def requireStandard57 (target : Name) : Elab.Command.CommandElabM Unit := do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in (← Lean.collectAxioms target) do
    unless allowed.contains ax do
      throwError "AUDIT57_FORBIDDEN {ax} in {target}"

run_cmd requireStandard57 ``Atlas.ProductLemmaFinal.lemma_5_7_rank
run_cmd requireStandard57 ``Atlas.Audit57.arithmeticBound

#print axioms Atlas.Paper57.uniform
run_cmd requireStandard57 ``Atlas.Paper57.uniform
run_cmd requireStandard57 ``Atlas.Paper57.mem_paperSet
run_cmd requireStandard57 ``Atlas.Paper57.first_unique
run_cmd requireStandard57 ``Atlas.Paper57.val_iff
run_cmd requireStandard57 ``Atlas.Paper57.nineAtTwo
run_cmd requireStandard57 ``Atlas.Paper57.nineNotAtThree
run_cmd requireStandard57 ``Atlas.Paper57.oneExcluded
