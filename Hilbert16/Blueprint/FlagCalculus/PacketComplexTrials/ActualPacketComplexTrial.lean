import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OldTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.TrialPieceBand
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealSubrooms
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TrialResiduals
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `ActualPacketComplexTrial`

One declaration of `Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- All numerical inputs at one actual packet sample. Only the prescribed
sample retains its full scalar path. Nearby independent source inputs use
the numerical equation on a smaller open room, without asserting they all
lie on that same scalar free path.

The actual residual trace, initial real lift, current-band lift and full
broad unknown ball are retained. Residual bounds are output data.
Source: 04-calculus.tex:825–925,943–967. -/
structure ActualPacketComplexTrial (S : RealSquarePacketSystem P)
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    {O : PacketRequest m n k b} (U : PacketTest F n b O)
    (sign : Bool) (band : Fin m) (z : ℂ) (N r broadOrder : ℕ)
    (M L broadConstant : ℝ) where
  equation : ComplexTubeEquation (n + k) q
  limitingJacobian : ComplexSpace q ≃L[ℂ] ComplexSpace q
  actual_linearization : equation.linearization = limitingJacobian.restrictScalars ℝ
  limiting_real : ∀ v : Space q, limitingJacobian (fun j => (v j : ℂ)) =
    fun j => (R.problem.linearization v j : ℂ)
  chart : LocalTubeChart P sign band equation
  trial : ComplexTubeTrial equation N
  residual : PiecewiseTrialResidual trial band.val
  field : ComplexRootFieldBounds equation r M L
  source : U.input z ∈ equation.sourceDomain
  real_source : packetRealSourcePath U z.re ∈ R.problem.sourceDomain
  reference : ∀ u, trial.reference (U.input z) u = B.value (packetRealSourcePath U u)
  anchor : trial.anchor (U.input z) = z.re
  height : trial.height (U.input z) = z.im
  broad_room : ∀ x,
    ‖x - branchTaylor B.value U (broadOrder - 1) z‖ ≤ broadConstant * |z.im| ^ broadOrder →
      (U.input z, x) ∈ equation.tube
  broad_accuracy : ‖trial.center (U.input z) - branchTaylor B.value U (broadOrder - 1) z‖ +
    trial.constant * |z.im| ^ N ≤ broadConstant * |z.im| ^ broadOrder
  traceLift : Fin (band.val + 1) → Tag
  first_lift : traceLift 0 = S.context.realLift
    (realOrdinaryGraphInput (packetRealSourcePath U z.re)
      (B.value (packetRealSourcePath U z.re)))
  last_lift : traceLift ⟨band.val, Nat.lt_succ_self _⟩ = chart.lift
  current : residual.current (U.input z) = ⟨band.val, Nat.lt_succ_self _⟩
  trace : ∀ (a : Fin (band.val + 1)) t,
    t ∈ Icc ((residual.pieces (U.input z)).cut a.val)
      ((residual.pieces (U.input z)).cut (a.val + 1)) → ∀ i,
    ∃ rep : RepresentativeAt
      ((P.equation i).raw sign ⟨(trialPieceBand band a).castSucc, 0⟩) (traceLift a)
      (ordinaryGraphInput (U.input (atHeight sign z.re t))
        (branchTaylor B.value U (N - 1) (atHeight sign z.re t))),
      (residual.pieces (U.input z)).residual a t i = rep.value
