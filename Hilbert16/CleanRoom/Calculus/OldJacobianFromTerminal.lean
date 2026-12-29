import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.CleanRoom.Calculus.TerminalJacobianColumns
import Hilbert16.CleanRoom.Calculus.OldComparisonJacobian
/-! # The old comparison margin from the limiting ordinary equations -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.LocalElimination
open Hilbert16.TerminalModels

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- The complex linearization of the selected terminal equations is also
the complexification of the real comparison room's limiting derivative.
Source: `04-calculus.tex:675–687,889–906`. -/
theorem PacketRealImplicitRoom.limitingComplexJacobian_real {S : RealSquarePacketSystem P}
    (room : PacketRealImplicitRoom S) (v : Space q) :
    limitingComplexJacobian (squareRealLinearization P) (fun j => (v j : ℂ)) =
      fun j => (room.problem.linearization v j : ℂ) := by
  have linearization : (squareRealLinearization P).toContinuousLinearMap =
      room.problem.linearization.toContinuousLinearMap := room.limiting_linearization.symm
  have same := congrArg (fun L : Space q →L[ℝ] Space q => L v) linearization
  exact (Hilbert16.CleanRoom.limitingComplexJacobian_real (squareRealLinearization P) v).trans
    (congrArg (complexifyLinear q) same)

end Hilbert16.CleanRoom
