[English](README.md) | [简体中文](README_zh.md)

# hilbert16-uniform-bound-lean4

极限环一致有界性的 Lean 4 证明：对每个次数 `d`，存在一个统一的上界，使得次数不超过 `d` 的每个平面实多项式向量场，极限环的个数都不超过它。这正是希尔伯特第十六问题第二部分所问的一致上界。定理断言这样的上界存在，但不给出具体数值。

- **作者：** Yao Xu（[@cadamcat](https://github.com/cadamcat)）。
- **版本：** v1.1.0。
- **日期：** 2026 年 12 月 29 日。
- **数学证明：** OpenAI，*Uniform bounds for planar polynomial limit cycles*（2026 年 9 月 24 日），[PDF 与 LaTeX 源文件](https://github.com/openai/math/tree/main/preprints/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026)。数学证明属于 OpenAI。
- **形式化：** 论文主定理及其证明所需全部内容的完整 Lean 4 证明，沿着论文的论证，从定义一直做到最后的计数。`Hilbert16/` 中的 14,172 个文件、约 250 万行 Lean 代码是为本仓库编写的；取自其他库的片段列在 [THIRD_PARTY.md](THIRD_PARTY.md) 中。
- 开发过程中使用了 AI 辅助；所有证明都由 Lean 4 内核检查。

## 陈述

[Hilbert16/Challenge.lean](Hilbert16/Challenge.lean) 包含定理的陈述和它用到的全部定义。这个文件只有 65 行，只导入 Mathlib。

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

- `PolynomialVectorField` 是一对二元实多项式，`DegreeLE d` 表示两者的全次数都不超过 `d`。
- 极限环是这样的周期轨道：它有一个开邻域，其中不含其他周期轨道。极限环在这里是平面上的点集，因此每个只计一次，不计重数。
- `encard` 是元素个数，取值为自然数或无穷。所以这个上界同时说明每个向量场只有有限多个极限环。

## 定理

```lean
theorem Hilbert16.Blueprint.main : Hilbert16.Statement
```

证明在 [Hilbert16/Blueprint/Main.lean](Hilbert16/Blueprint/Main.lean) 中，[Submission.lean](Submission.lean) 以 `Submission.solution` 之名重述了它。Lean 打印出的公理为

```
'Submission.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

这是 Lean 的三条标准公理。本仓库的代码中唯一的 `sorry` 在 [LimitCycleChallenge.lean](LimitCycleChallenge.lean) 里：这个文件供 Comparator 使用，只写出定理而不给证明，默认构建不包含它。

## 构建与检查

| | |
| --- | --- |
| Lean | `v4.34.1`（[lean-toolchain](lean-toolchain)） |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612`（[lake-manifest.json](lake-manifest.json)） |
| 编译的 Lean 文件 | 14,357 = `Hilbert16/` 中 14,172 个 + `OAI/` 中 108 个 + `Schoenflies/` 中 76 个 + 根文件 `Hilbert16.lean` |
| 规模（含注释和空行） | 约 260 万行，其中 `Hilbert16/` 约 250 万行 |
| 使用 Mathlib 缓存，其余从零构建 | 在 16 个核心（AMD Zen 4，最高 5.7 GHz）、28 GB 内存上约 1.9 小时 |

安装 [elan](https://github.com/leanprover/elan) 后，在仓库目录中运行：

```sh
lake exe cache get
lake build
lake env lean Submission.lean
```

第一条命令下载编译好的 Mathlib，第二条编译整个证明，第三条据此检查 `Submission.lean`。要打印公理，在 `Submission.lean` 末尾加上一行 `#print axioms Submission.solution` 即可。

`lake env leanchecker --fresh Hilbert16.Blueprint.Main` 把定理及其依赖的一切（包括 Mathlib）重新交给 Lean 内核检查。

### Comparator 与 nanoda

[Comparator](https://github.com/leanprover/comparator) 检查三件事：`Hilbert16.Blueprint.main` 的陈述与 [LimitCycleChallenge.lean](LimitCycleChallenge.lean) 中的完全一致，只用到上述三条公理，并被 Lean 内核接受。配置文件 [comparator.json](comparator.json) 还要求用 [nanoda](https://github.com/ammkrn/nanoda_lib) 检查，这是一个用 Rust 独立编写的内核。与本工具链对应的版本为

| 工具 | 提交 |
| --- | --- |
| Comparator v4.34.0 | `d03acab154d269c06e60e4de7e4cc85deebff94b` |
| [lean4export](https://github.com/leanprover/lean4export) v4.34.0 | `076e8e57707e813375e8f9da8bf989799ace9680` |
| nanoda | `3a2407216ee84a75f9e1aead6803d0578be06ae7` |
| [landrun](https://github.com/Zouuup/landrun) 0.2.1，沙箱，需要支持 Landlock 的 Linux | `69e763080fda1da648f19f3c427fa9321f532e7b` |

用 Lean v4.34.1 构建前两个工具，按 Comparator 的 README 把 `landrun`、`lean4export` 和 `nanoda_bin` 放到 `PATH` 中，然后运行

```sh
lake env path/to/comparator comparator.json
```

## 独立检查

这些检查都针对 v1.1.0 的 Lean 文件，使用上述构建得到的编译结果。

- **Comparator**，在 landrun 沙箱中运行：通过。`Hilbert16.Blueprint.main` 的陈述与 `LimitCycleChallenge.lean` 中的完全一致，只用到那三条公理，nanoda 和 Lean 内核都接受这个证明。用时约 1 小时，内存约 27 GB。
- **内核重放**：通过。Lean 内核把全部 25,622 个编译结果中证明可以用到的每一条声明重新检查了一遍，共一百多万条，包括 Mathlib 和 Lean 自带库中的声明。5 个进程并行，用时约 14 分钟，内存约 21 GB。
- 对 `Hilbert16.Blueprint.Main` 运行 **`leanchecker --fresh`**：通过。用时约 46 分钟，内存约 17 GB。

## 相对 v1.0.0 的变化

定理和它的陈述没有变：`Hilbert16/Challenge.lean`、`LimitCycleChallenge.lean`、`Submission.lean` 和 `comparator.json` 都原样保留。`Hilbert16/` 整体变短了：文件从 20,005 个减到 14,172 个，代码从约 380 万行减到约 250 万行。

- **删去的内容：** 定理没有用到的 33,662 条声明，连同只含这类声明的 5,833 个文件；同一文件的其他导入已经带入的导入行；`#print axioms` 行，以及与 lakefile 重复的选项。
- **没有改写：** 除了导入行和一行 `open`，每个文件都是 v1.0.0 的文件删去若干行的结果。
- **编译结果的比较：** v1.1.0 共有 206,635 条声明，包括自动生成的。其中 205,393 条与 v1.0.0 中的完全相同，陈述和证明项都一样；252 条只有约束变量的名字不同；19 条只差一处内核会忽略的标注；964 条在把 Lean 如今改在另一个模块中生成的自动辅助引理与原来的对应起来之后相同。其余 7 条是六个宏和一条自动生成的引理，定理没有用到它们。
- **仍可查阅：** 删去的结果都在标签 [v1.0.0](https://github.com/cadamcat/hilbert16-uniform-bound-lean4/tree/v1.0.0) 中。
- **MAP.md：** 表中原来列出的声明如已删去，就换成定理用到的其他声明。2.7、5.2 和 5.6 三条由 "states it" 改为 "in part"，因为完整写出这三条的声明并没有被定理用到，已经删去。

## 阅读证明

[MAP.md](MAP.md) 按编号列出论文中的陈述和与之对应的 Lean 声明。Lean 文件的注释以 LaTeX 文件名加行号引用论文，例如 `03-separation.tex:222–254`。少数注释引用的是一篇论文纯文本版的行号，这个文本不在仓库中：

- `refs/lion-rolin-1997-aif-1583.txt`：J.-M. Lion、J.-P. Rolin，*Théorème de préparation pour les fonctions logarithmico-exponentielles*，Annales de l'Institut Fourier 47 (1997)，859–884。

`Main.lean` 分四步完成证明。固定正方形中的双曲周期轨道，除去个数由次数控制的一部分，都由有限多个解析方程组之一表示（`matching_systems`）。对参数的每个取值，这种方程组的解集的连通分支个数有界（`projection_count`）。按这些分支清点所表示的轨道，就得到正方形中双曲周期轨道个数的上界（`matching_count`）。最后，平面的缩放和向量场的微小旋转把任意有限多个极限环化为这一情形（`finite_selection_scaling`、`finite_selection_rotation`）。

`Hilbert16/Blueprint` 包含定义和各节的主要陈述，证明大多在其他目录中：

| 论文章节 | `Hilbert16` 中的目录 |
| --- | --- |
| 2. 对数旗 | `FlagSequences`, `FlagPaths`, `FlagContours`, `SafeColumns`, `ChartRoomContinuation` |
| 3. 包的分离 | `Separation`, `PackageProofs`, `ZeroTargets`, `RootTargets` |
| 4. 包演算 | `CleanRoom`, `PacketCalculus`, `ExponentialMonomial`, `OrdinaryPacketPackages`, `FramePolynomial`, `OwningSymbols`, `InversePackets`, `IndependentDerivatives`, `AnalyticOperations`, `TerminalAtlas` |
| 5. 消元 | `EliminationCharts`, `EliminationCenterPackages`, `EliminationNumerics`, `LocalElimination`, `RetestCompatibility` |
| 6. 加性通道 | `AdditiveA`, `AdditiveB`, `AdditivePrimitives` |
| 7. 单速率通道 | `OneRateLayers`, `OneRateStable` |
| 8. 混合通道 | `MixedLayers` |
| 9. 剖分 | `Preparation`, `SetCells`, `ScalarSubdivision`, `RegularSubdivision`, `ResonantRedo`, `BoundaryPassages` |
| 10. 终端通道 | `BoxKernels`, `PowerAnnuli`, `TerminalAnnuli`, `TerminalModels`, `RawPackets` |
| 11. 计数 | `ProjectionCount`, `MatchingSystems`, `MatchingCount`, `GeneratorJets`, `Rotation`, `Flows`, `Scaling` |

`Pending` 之类的目录名是历史遗留，其中的证明都是完整的。

## 来源与许可证

本仓库采用 Apache License 2.0（[LICENSE](LICENSE)）。`OAI` 和 `Schoenflies` 是其他作者文件的副本，许可证相同，见 [THIRD_PARTY.md](THIRD_PARTY.md) 和 [NOTICE](NOTICE)。

```bibtex
@misc{OpenAI2026LimitCycles,
  author       = {{OpenAI}},
  title        = {Uniform bounds for planar polynomial limit cycles},
  howpublished = {OpenAI Math Release preprint, \url{https://github.com/openai/math}},
  month        = sep,
  year         = {2026}
}
```
