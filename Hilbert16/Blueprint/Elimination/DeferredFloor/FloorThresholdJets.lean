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
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorLogSize
import Hilbert16.Blueprint.Elimination.DeferredFloor.OrdinaryScaleLog
import Hilbert16.Blueprint.Elimination.DeferredFloor.OrdinaryVariation
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks

/-!
# `FloorThresholdJets`

One declaration of `Hilbert16.Blueprint.Elimination.DeferredFloor`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {m k n : ℕ} {F : FlagSignature m k}

/-- Background derivatives have polynomial logarithmic bounds only at the
specified scale-log threshold. No inverse-monomial moderation is assumed.
All derivatives here hold the old free inputs fixed.
Source: `05-elimination.tex:993–1000`. -/
structure FloorThresholdJets (C : CurrentScaleChart F n) (δ : NumericalWidth)
    (order : ℕ) where
  radius : ℝ
  radius_positive : 0 < radius
  radius_small : radius < C.room
  estimates : ∀ (power : ℕ) (B : ℝ), 0 < B →
    ∃ (derivativePower : ℕ) (constant : ℝ), 0 < constant ∧
      ∀ᶠ q in atTop, ∀ (i : Fin m) (t : Space n),
        t ∈ Metric.ball (sourceBlock (C.point q)) radius →
        |ordinaryScaleLog C i q t| ≤ B * floorLogSize δ q ^ power →
        ordinaryVariation C q t ∈ C.domain q ∧
        ∀ j, j ≤ order → ‖iteratedFDeriv ℝ j (ordinaryScaleLog C i q) t‖ ≤
          constant * floorLogSize δ q ^ derivativePower
