import Lake
open Lake DSL

package «nanoimage-formal» where
  leanOptions := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

@[default_target]
lean_lib «NANO» where
  srcDir := "."

/-- Differential-testing driver (see formal/tools/cdiff.py). -/
lean_exe «cdiff» where
  root := `CDiff
