# Third-party sources

- **Mathlib** ([leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4)), Apache-2.0. A build dependency, pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612` in [lake-manifest.json](lake-manifest.json); no Mathlib file is copied here.
- **OpenAI's library** ([openai/math](https://github.com/openai/math), directory `lean`), Apache-2.0 ([OAI/LICENSE](OAI/LICENSE)). The 108 Lean files in `OAI/` are unchanged copies from commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`; they are the files of that library which this proof imports.
- **The Jordan–Schönflies theorem in Lean** by Álvaro Begué ([alonamaloh/schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean)), Apache-2.0 ([Schoenflies/LICENSE](Schoenflies/LICENSE)). The 76 Lean files in `Schoenflies/` come from commit `05a43d29cde026618777db3d4e4316204ccca237`, with the changes that the compatibility patch `lean/patches/schoenflies-lean-lean4341.patch` of openai/math (commit above) makes in 32 of them and no others.
- **OpenAI's formal statement for quintic Liénard systems** (`lean/ComparatorChallenges/QuinticLienard.lean` in openai/math, commit above), Apache-2.0. The definitions `IsSolution`, `IsPeriodicOrbit` and `IsLimitCycle` in `Hilbert16/Challenge.lean` and `LimitCycleChallenge.lean` are adapted from it: Liénard systems are replaced by arbitrary polynomial vector fields.

Eight files in `Hilbert16/` contain passages taken word for word or with small changes from OpenAI's library (commit above, Apache-2.0) or from Mathlib. Each of them names its source in a comment near the top. The passages stand in new files with other text around them, and some were changed.

| File in `Hilbert16/` | Source | Content |
| --- | --- | --- |
| `AdditivePrimitives/PolydiscCauchy.lean` | `OAI/Analysis/SymmetricDomains/AnalyticNhdDifferentiableAffine.lean` | most of the file: the iterated Cauchy formula on a polydisc and analyticity of differentiable functions |
| `MixedLayers/Pending/MixedPassagePieces.lean` | the same file | parts of the proofs of the same facts |
| `ComplexExtension/StrongUnit.lean` | `OAI/Analysis/SymmetricDomains/Vector.lean`, `VectorLift.lean` | the complex extension of a real power series |
| `RawPackets/Pending/OrdinaryAnalyticAtomFrame.lean` | `OAI/Analysis/SymmetricDomains/Vector.lean` | parts of the same construction |
| `MixedLayers/Pending/ClusterEstimatePieces.lean` | `OAI/Analysis/PathSelection/ParameterIntegrals.lean` | parts of proofs on integrals with parameters |
| `Flows/AnalyticPathMap.lean`, `PowerAnnuli/Additive/BKernel/Pending/Kernel.lean` | `OAI/Geometry/SplitTangent/TensorVanishing.lean` | short parts of proofs |
| `OneRateLayers/PathSupply/Pending/ExpInterpolantAnalytic.lean` | Mathlib, `Mathlib/Topology/MetricSpace/CauSeqFilter.lean` | the proof that a Cauchy sequence tends to its limit |

The proof follows OpenAI's manuscript *Uniform bounds for planar polynomial limit cycles* (24 September 2026). The manuscript is cited by file and line and is not included.
