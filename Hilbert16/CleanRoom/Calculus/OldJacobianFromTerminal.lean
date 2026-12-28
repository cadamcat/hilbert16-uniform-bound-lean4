import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.OldBandRead
import Hilbert16.CleanRoom.Calculus.OldComparisonJacobian
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.TerminalJacobianColumns
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The old comparison margin from the limiting ordinary equations -/

set_option autoImplicit false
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

/-- A fixed ordinary room and one accuracy for the actual old unknown
jets pay the strict contraction comparison. The first term reads the
terminal equation at the actual trial input, and only its neighborhood
size is chosen before the old trials. Source: `04-calculus.tex:839–855,889–906`. -/
theorem oldComparisonJetMargin_from_terminal (P : OrdinaryImplicitProblem Tag F n q b u) :
    let J := (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧
      ∀ {sign : Bool} {band : Fin m} {mark : Tag}
        {y : ComplexSpace (n + k)} {z : ℂ} {x : ComplexSpace q}
        {law : ∀ i, ComplexDatumLaw (P.equation i)}
        {request : Fin q → PacketRequest m (n + q) k (Fin.append b u)}
        (reads : ∀ i, OldBandRead (law i) (request i) sign band 0 z (ordinaryGraphInput y x)),
        (∀ i, (reads i).mark = mark) →
        (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y x) ∈ ball (complexify (Fin.append b u)) r →
        (∀ i j : Fin q, ∀ imaginary : Bool,
          ‖(reads i).jet [(Fin.castAdd k (Fin.natAdd n j), imaginary)] -
            complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
              (ordinaryCoefficientExtension ((P.equation i).coefficient true 0).value)
              (ordinaryGraphInput y x)‖ ≤ η) →
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun a => originalComparisonEquation P sign band mark (y, a)) x)‖ < (1 / 2 : ℝ) := by
  let J := (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ
  obtain ⟨ε, positive, margin⟩ := oldComparisonJetMargin P J
  obtain ⟨r, hr, ordinary⟩ := terminalUnknownColumns_near P (half_pos positive)
  refine ⟨r, ε / 2, hr, half_pos positive, ?_⟩
  intro sign band mark y z x law request reads marked inside estimates
  apply margin reads marked
  intro i j imaginary
  let v : ComplexSpace q := Pi.single j (if imaginary then Complex.I else 1)
  let old := (reads i).jet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
  let terminal := complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
    (ordinaryCoefficientExtension ((P.equation i).coefficient true 0).value) (ordinaryGraphInput y x)
  change ‖J v i - old‖ ≤ ε
  calc
    _ ≤ ‖J v i - terminal‖ + ‖old - terminal‖ := by
      simpa only [dist_eq_norm] using dist_triangle_right (J v i) old terminal
    _ ≤ ε / 2 + ε / 2 := add_le_add ((ordinary true).2 _ inside i j imaginary) (estimates i j imaginary)
    _ = ε := add_halves ε

#print axioms PacketRealImplicitRoom.limitingComplexJacobian_real
#print axioms oldComparisonJetMargin_from_terminal

end Hilbert16.CleanRoom
