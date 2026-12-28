import Lake
open Lake DSL

package Hilbert16

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

/-- Files of OpenAI's mathematics library, copied unchanged; Apache-2.0, see `THIRD_PARTY.md`. -/
lean_lib OAI where
  globs := #[.submodules `OAI]
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- Files of the Jordan–Schönflies formalization by Álvaro Begué with OpenAI's compatibility patch; Apache-2.0, see `THIRD_PARTY.md`. -/
lean_lib Schoenflies where
  globs := #[.submodules `Schoenflies]
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`weak.linter.mathlibStandardSet, true⟩, ⟨`maxSynthPendingDepth, 3⟩]

@[default_target]
lean_lib Hilbert16 where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- The statement alone, for a check with Comparator. It contains one `sorry` on purpose and is not built by default. -/
lean_lib LimitCycleChallenge where
  leanOptions := #[⟨`autoImplicit, false⟩]
