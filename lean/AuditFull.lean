import FourierBounds
import FourierBounds.HQC1.Main
import Lean.Util.CollectAxioms

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let compilerAux := #[`FourierBounds.Cert.Plan1D.ctorIdx._impl,
                       `FourierBounds.Cert.MergePlan.ctorIdx._impl,
                       `FourierBounds.Cert.BinTree.ctorIdx._impl]
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`FourierBounds).isPrefixOf mod do continue
    modules := modules + 1
    let mut found := 0
    for ci in data.constants do
      let axs ← collectAxioms ci.name
      let extra := axs.filter fun a => !(allowed.contains a)
      if !extra.isEmpty then throwError "Unexpected axiom for {ci.name}: {extra}"
      if ci.isUnsafe && !(compilerAux.contains ci.name) then
        throwError "Unexpected unsafe declaration {ci.name}"
      if ci.isAxiom then throwError "Declared axiom: {ci.name}"
      if ci.isTheorem then found := found + 1
      count := count + 1
    thms := thms + found
    IO.println s!"{mod}  constants {data.constants.size}  theorem declarations {found}"
  IO.println s!"Checked {count} constants in {modules} modules, including {thms} theorem declarations."
  if modules != 88 || thms == 0 then throwError "Unexpected module count: {modules}"

#print axioms FourierBounds.HQC1.hqc1_cyclic_eta40
#print axioms FourierBounds.HQC1.hqc1_cyclic_eta100
#print axioms FourierBounds.HQC1.hqc1_cyclic_eta200
#print axioms FourierBounds.HQC1.hqc1_cyclic_eta275
#print axioms FourierBounds.HQC1.hqc1_gap_eta40
#print axioms FourierBounds.HQC1.hqc1_gap_eta100
#print axioms FourierBounds.HQC1.hqc1_gap_eta200
#print axioms FourierBounds.HQC1.hqc1_gap_eta275
#print axioms FourierBounds.HQC1.hqc1_cyclic_lt_gauss_eta275
