import Lake
open Lake DSL

package «nanoimage-formal» where
  leanOptions := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

require «lean-zip» from git
  "https://github.com/kim-em/lean-zip" @ "2f7a63f38195bc667a926881b55d10c9f8a88eeb"

@[default_target]
lean_lib «NANO» where
  srcDir := "."

/-- Differential-testing driver (see formal/tools/cdiff.py). -/
lean_exe «cdiff» where
  root := `CDiff
