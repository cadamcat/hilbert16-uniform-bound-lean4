import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `PacketRealImplicitRoom`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealPacketEquation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- A genuine fixed real contraction room for these exact packet
equations. Every point of the full unknown ball is admissible for every
old equation and the common background chart. Cofinality concerns all
actual target sequences, keeping their original independent free inputs.
Source: 04-calculus.tex:675–687. -/
structure PacketRealImplicitRoom (S : RealSquarePacketSystem P) where
  problem : RealRegularImplicitProblem (n + k) q
  root_eq : problem.root = root
  actual_equation : problem.equation = S.equation
  limiting_linearization : problem.linearization.toContinuousLinearMap =
    fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) root
  context_room : ∀ y ∈ problem.sourceDomain, ∀ x ∈ Metric.closedBall root problem.radius,
    realOrdinaryGraphInput y x ∈ S.context.realDomain
  equation_room : ∀ y ∈ problem.sourceDomain, ∀ x ∈ Metric.closedBall root problem.radius,
    ∀ i, realOrdinaryGraphInput y x ∈ (S.tuple.core i).realDomain
  cofinal : ∀ R : PacketRequest m (n + q) k (Fin.append b root),
    ∃ R' : PacketRequest m (n + q) k (Fin.append b root), R.Refines R' ∧
      ∀ T : PacketTargets S.context R',
        ∀ᶠ a in atTop, eraseGraphState (T.point a) ∈ problem.sourceDomain
  anchorIndex : ℕ
  anchor : problem.sourcePoint = eraseGraphState (S.contextData.regime.point anchorIndex)
