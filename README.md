[English](README.md) | [简体中文](README_zh.md)

# hilbert16-uniform-bound-lean4

A Lean 4 proof of the uniform boundedness of limit cycles: for each degree `d` there is one bound for the number of limit cycles of all real planar polynomial vector fields of degree at most `d`. This is the uniform bound asked for in the second part of Hilbert's sixteenth problem. The theorem says that such a bound exists; it gives no explicit value.

- **Author:** Yao Xu ([@cadamcat](https://github.com/cadamcat)).
- **Version:** v1.1.0.
- **Date:** 29 December 2026.
- **Mathematics:** OpenAI, *Uniform bounds for planar polynomial limit cycles* (24 September 2026), [PDF and LaTeX source](https://github.com/openai/math/tree/main/preprints/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026). The mathematical proof is OpenAI's.
- **Formalization:** a complete Lean 4 proof of the manuscript's main theorem and of everything its proof needs, following the argument from the definitions to the final count. The 14,172 files in `Hilbert16/`, about 2.5 million lines of Lean, were written for this repository; passages taken from other libraries are listed in [THIRD_PARTY.md](THIRD_PARTY.md).
- Developed with AI assistance; all proofs are verified by the Lean 4 kernel.

## The statement

[Hilbert16/Challenge.lean](Hilbert16/Challenge.lean) contains the statement and every definition it uses. The file has 65 lines and imports only Mathlib.

```lean
def IsSolution (V : PolynomialVectorField) (z : ℝ → Plane) : Prop :=
  ∀ t : ℝ, HasDerivAt z (V.toFun (z t)) t

def IsPeriodicOrbit (V : PolynomialVectorField) (C : Set Plane) : Prop :=
  ∃ (z : ℝ → Plane) (T : ℝ),
    IsSolution V z ∧ 0 < T ∧ Function.Periodic z T ∧
      (∃ s t : ℝ, z s ≠ z t) ∧ C = Set.range z

def IsLimitCycle (V : PolynomialVectorField) (C : Set Plane) : Prop :=
  IsPeriodicOrbit V C ∧
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
      ∀ C' : Set Plane, IsPeriodicOrbit V C' → C' ⊆ U → C' = C

def limitCycles (V : PolynomialVectorField) : Set (Set Plane) :=
  {C | IsLimitCycle V C}

def Statement : Prop :=
  ∀ d : ℕ, ∃ B : ℕ, ∀ V : PolynomialVectorField,
    V.DegreeLE d → (limitCycles V).encard ≤ B
```

- A `PolynomialVectorField` is a pair of real polynomials in two variables, and `DegreeLE d` bounds the total degree of both by `d`.
- A limit cycle is a periodic orbit with an open neighborhood that contains no other periodic orbit. It is a set of points, so it counts once, without multiplicity.
- `encard` is the number of elements as a natural number or infinity. The bound therefore also says that each field has only finitely many limit cycles.

## The theorem

```lean
theorem Hilbert16.Blueprint.main : Hilbert16.Statement
```

It is proved in [Hilbert16/Blueprint/Main.lean](Hilbert16/Blueprint/Main.lean), and [Submission.lean](Submission.lean) restates it as `Submission.solution`. Lean prints its axioms as

```
'Submission.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean. The only `sorry` in the code of this repository is in [LimitCycleChallenge.lean](LimitCycleChallenge.lean), which states the theorem without its proof for Comparator and is not part of the default build.

## Build and check

| | |
| --- | --- |
| Lean | `v4.34.1` ([lean-toolchain](lean-toolchain)) |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` ([lake-manifest.json](lake-manifest.json)) |
| Lean files compiled | 14,357 = 14,172 in `Hilbert16/` + 108 in `OAI/` + 76 in `Schoenflies/` + the root file `Hilbert16.lean` |
| Size, with comments and blank lines | about 2.6 million lines, of which about 2.5 million in `Hilbert16/` |
| Build from nothing, with the Mathlib cache | about 1.9 hours on 16 cores (AMD Zen 4, up to 5.7 GHz), in 28 GB of memory |

With [elan](https://github.com/leanprover/elan) installed, run in the repository:

```sh
lake exe cache get
lake build
lake env lean Submission.lean
```

The first command downloads the compiled Mathlib, the second compiles the proof, and the third checks `Submission.lean` against it. To print the axioms, add the line `#print axioms Submission.solution` at the end of `Submission.lean`.

`lake env leanchecker --fresh Hilbert16.Blueprint.Main` sends the theorem and everything it depends on, Mathlib included, to the Lean kernel again.

### Comparator and nanoda

[Comparator](https://github.com/leanprover/comparator) checks that `Hilbert16.Blueprint.main` has exactly the statement in [LimitCycleChallenge.lean](LimitCycleChallenge.lean), uses only the three axioms, and is accepted by the Lean kernel. The configuration [comparator.json](comparator.json) also asks for [nanoda](https://github.com/ammkrn/nanoda_lib), a kernel written independently in Rust. The versions for this toolchain are

| Tool | Commit |
| --- | --- |
| Comparator v4.34.0 | `d03acab154d269c06e60e4de7e4cc85deebff94b` |
| [lean4export](https://github.com/leanprover/lean4export) v4.34.0 | `076e8e57707e813375e8f9da8bf989799ace9680` |
| nanoda | `3a2407216ee84a75f9e1aead6803d0578be06ae7` |
| [landrun](https://github.com/Zouuup/landrun) 0.2.1, the sandbox; needs Linux with Landlock | `69e763080fda1da648f19f3c427fa9321f532e7b` |

Build the two Lean tools with Lean v4.34.1, put `landrun`, `lean4export` and `nanoda_bin` on `PATH` as the README of Comparator describes, and run

```sh
lake env path/to/comparator comparator.json
```

## Independent checks

The checks were run on the Lean files of v1.1.0, with the compiled files of the build above.

- **Comparator**, in the landrun sandbox: passed. `Hilbert16.Blueprint.main` has exactly the statement in `LimitCycleChallenge.lean` and uses only the three axioms, and both nanoda and the Lean kernel accept the proof. It took about 1 hour and 27 GB of memory.
- **Kernel replay**: passed. The Lean kernel checked again every declaration that a proof can use in all 25,622 compiled files, more than a million, including those of Mathlib and of Lean's own library. It took about 14 minutes with 5 processes and 21 GB of memory.
- **`leanchecker --fresh`** on `Hilbert16.Blueprint.Main`: passed. It took about 46 minutes and 17 GB of memory.

## Changes since v1.0.0

The theorem and its statement are the same: `Hilbert16/Challenge.lean`, `LimitCycleChallenge.lean`, `Submission.lean` and `comparator.json` are unchanged. `Hilbert16/` as a whole is shorter: 14,172 files instead of 20,005, and about 2.5 million lines instead of 3.8 million.

- **Removed:** 33,662 declarations that the theorem does not use, with 5,833 files that contained nothing else; import lines that other imports of the same file imply; `#print axioms` lines and options that repeat the lakefile.
- **Not rewritten:** apart from the import lines and one `open` line, every file is the file of v1.0.0 with lines left out.
- **Compared in compiled form:** v1.1.0 has 206,635 declarations, automatic ones included. 205,393 are exactly equal to those of v1.0.0, statement and proof term. 252 differ only in names of bound variables, and 19 only in an annotation that the kernel ignores. 964 are equal after automatic helper lemmas that Lean now makes in another module are matched with the old ones. The remaining 7, six macros and one automatic lemma, are not used by the theorem.
- **Still available:** all removed results are in the tag [v1.0.0](https://github.com/cadamcat/hilbert16-uniform-bound-lean4/tree/v1.0.0).
- **MAP.md:** where a declaration named there was removed, the table names others that the theorem uses. The entries 2.7, 5.2 and 5.6 changed from "states it" to "in part", because the declarations that stated them in full are not used by the theorem and were removed.

## Reading the proof

[MAP.md](MAP.md) lists the numbered statements of the manuscript with the Lean declarations that correspond to them. Comments in the Lean files cite the manuscript by LaTeX file and line, for example `03-separation.tex:222–254`. A few cite line numbers in a plain-text version of a paper, which is not included:

- `refs/lion-rolin-1997-aif-1583.txt`: J.-M. Lion, J.-P. Rolin, *Théorème de préparation pour les fonctions logarithmico-exponentielles*, Annales de l'Institut Fourier 47 (1997), 859–884.

`Main.lean` puts the proof together in four steps. Every hyperbolic periodic orbit in a fixed square, except for a number bounded in terms of the degree, is represented in one of finitely many analytic systems (`matching_systems`). The solution set of such a system has a bounded number of connected components for each value of the parameters (`projection_count`). Counting the represented orbits by these components bounds the hyperbolic orbits in the square (`matching_count`). Scaling the plane and a small rotation of the field carry any finite set of limit cycles over to this case (`finite_selection_scaling`, `finite_selection_rotation`).

`Hilbert16/Blueprint` has the definitions and the main statement of each section. The proofs are mostly in the other directories:

| Section of the manuscript | Directories in `Hilbert16` |
| --- | --- |
| 2. Logarithmic flags | `FlagSequences`, `FlagPaths`, `FlagContours`, `SafeColumns`, `ChartRoomContinuation` |
| 3. Separation of packets | `Separation`, `PackageProofs`, `ZeroTargets`, `RootTargets` |
| 4. Packet calculus | `CleanRoom`, `PacketCalculus`, `ExponentialMonomial`, `OrdinaryPacketPackages`, `FramePolynomial`, `OwningSymbols`, `InversePackets`, `IndependentDerivatives`, `AnalyticOperations`, `TerminalAtlas` |
| 5. Elimination | `EliminationCharts`, `EliminationCenterPackages`, `EliminationNumerics`, `LocalElimination`, `RetestCompatibility` |
| 6. Additive passages | `AdditiveA`, `AdditiveB`, `AdditivePrimitives` |
| 7. One-rate passages | `OneRateLayers`, `OneRateStable` |
| 8. Mixed passages | `MixedLayers` |
| 9. Subdivision | `Preparation`, `SetCells`, `ScalarSubdivision`, `RegularSubdivision`, `ResonantRedo`, `BoundaryPassages` |
| 10. Terminal passages | `BoxKernels`, `PowerAnnuli`, `TerminalAnnuli`, `TerminalModels`, `RawPackets` |
| 11. Counting | `ProjectionCount`, `MatchingSystems`, `MatchingCount`, `GeneratorJets`, `Rotation`, `Flows`, `Scaling` |

Directory names such as `Pending` are historical; all proofs in them are complete.

## Sources and licence

Licensed under the Apache License 2.0 ([LICENSE](LICENSE)). `OAI` and `Schoenflies` are copies of files by other authors under the same licence; [THIRD_PARTY.md](THIRD_PARTY.md) and [NOTICE](NOTICE) name them.

```bibtex
@misc{OpenAI2026LimitCycles,
  author       = {{OpenAI}},
  title        = {Uniform bounds for planar polynomial limit cycles},
  howpublished = {OpenAI Math Release preprint, \url{https://github.com/openai/math}},
  month        = sep,
  year         = {2026}
}
```
