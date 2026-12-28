import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `RealSquarePacketSystem`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealPacketEquation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Reality and a common old packet chart for the actual square equations.
The limiting root and its regular Jacobian are those of P; the central
functions are its actual packet equations, rather than just their formal
ordinary coefficients. Source: 04-calculus.tex:210–220,675–687. -/
structure RealSquarePacketSystem (P : OrdinaryImplicitProblem Tag F n q b root) where
  context : PacketCore Tag F (n + q) (Fin.append b root)
  contextData : PacketData context
  tuple : PacketTuple context q
  equations : ∀ i, tuple.core i = P.equation i
  real_values : ∀ i x, x ∈ (tuple.core i).realDomain →
    ((tuple.core i).realFunction x).im = 0
