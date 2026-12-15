import Lean

open Lean Elab Command

/-! Submit elaborator-independent declarations to the actual Lean kernel. -/
elab "#check_kernel_controls" : command => do
  let env ← getEnv
  let proof := mkConst ``True.intro
  let valid := Declaration.thmDecl {
    name := `CalipseKernelControlValid
    levelParams := []
    type := mkConst ``True
    value := proof
  }
  let invalid := Declaration.thmDecl {
    name := `CalipseKernelControlInvalid
    levelParams := []
    type := mkConst ``False
    value := proof
  }
  match env.addDeclCore 0 valid none (doCheck := true) with
  | .error _ => throwError "Kernel rejected valid control True.intro : True"
  | .ok _ => pure ()
  match env.addDeclCore 0 invalid none (doCheck := true) with
  | .error (.declTypeMismatch ..) => pure ()
  | .error _ => throwError "Kernel rejected invalid control for an unexpected reason"
  | .ok _ => throwError "Kernel accepted invalid control True.intro : False"
  logInfo "CALIPSE kernel controls: accepted valid proof and rejected type mismatch"

#check_kernel_controls
