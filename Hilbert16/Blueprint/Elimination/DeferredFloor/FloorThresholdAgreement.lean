import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorLogSize
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks

/-!
# `FloorThresholdAgreement`

One declaration of `Hilbert16.Blueprint.Elimination.DeferredFloor`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Agreement is symmetric: a very large logarithm cannot enter a bounded
threshold range after the perturbation. The estimate is requested whenever
either endpoint is in that range. Source: `05-elimination.tex:993–1007`. -/
def FloorThresholdAgreement (δ : NumericalWidth) (f g : ℕ → ℝ) : Prop :=
  ∀ (power : ℕ) (B : ℝ), 0 < B → ∀ N : ℕ, ∀ᶠ q in atTop,
    |f q| ≤ B * floorLogSize δ q ^ power ∨
      |g q| ≤ B * floorLogSize δ q ^ power → |g q - f q| ≤ δ.value q ^ N
