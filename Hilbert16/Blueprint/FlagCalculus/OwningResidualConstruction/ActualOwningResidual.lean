import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientUnits.AmbientOuterTaylorUnit
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningApproximationControl
import Hilbert16.Blueprint.FlagCalculus.OwningFiniteSums
import Hilbert16.Blueprint.FlagCalculus.OwningRooms.Expansion
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.ActualPacketComplexTrial
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `ActualOwningResidual`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OwningResidualConstruction`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {O : PacketRequest m n k b} {U : PacketTest F n b O}
  {sign : Bool} {band : Fin m} {z : ℂ} {budget : ℝ}
  {selected : FiniteOwningTruncations P sign band budget}
  {N r broadOrder : ℕ} {M L broadConstant C precision : ℝ}

/-- The finite ambient coefficients and the actual differentiated residual
of their candidate. Both the candidate's full-room containment and its
residual derivatives are outputs of the numerical construction.
Source: 04-calculus.tex:1012–1073. -/
structure ActualOwningResidual
    (V : ActualFiniteOwningPair S R B U sign band z budget selected N r broadOrder
      M L broadConstant C precision)
    {accuracy : ℝ} (T : OwningCorrectionTruncation selected.seeds accuracy)
    (order : ℕ) (candidateBound prefactor : ℝ) where
  outerTaylor : FiniteOuterTaylorSystem V.outer
  unit : AmbientOuterTaylorUnit outerTaylor
  control : OwningApproximationControl
    (V.expansion unit.ambient T.terms T.positive) order candidateBound
      (fun y => prefactor * Real.exp (-accuracy * (V.rate (y, V.innerRoot.value y)).re))
