import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.ScheduledAlgebraPreparation
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeInputs
import Hilbert16.CleanRoom.Calculus.ScheduledNativeExtensions
import Hilbert16.CleanRoom.Calculus.ScheduledPolynomialPreparation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedAlgebra
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.JointRequestKeepsHeld
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolynomialSourceEntries
/-! # The finite preparations of the formula calculation

Each source plan lists its transition parents, matching children
and fixed zero occurrences. The retained derivative and displayed
maps pass the held guard on the actual selected inputs. Repeated
polynomial arguments read the same old occurrence.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:95–158,185–241,245–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FramePolynomial
open Hilbert16.PacketCalculus Hilbert16.OrdinaryPacketPackages Hilbert16.RetestCompatibility.DerivativePassive
open PacketFormula JointGrowth PositiveAnalytic

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem sourcePlanPreserves (C : PacketCore Tag F n b) : SourcePlanPreserves C := by
  intro R Q items entries
  have kept := buildInitialSourcePlan_heldItemsCovered C items
  have prefixes := buildInitialSourcePlan_entryPrefixes C items entries
  exact ⟨⟨kept.labels, kept.uses, kept.normalizations, kept.transitions, kept.earlierTransitions⟩,
    fun j hj => prefixes j hj⟩

set_option maxHeartbeats 2600000 in
theorem algebraItems (P : RealPacketField Tag F n b) : AlgebraItems P where
  close := usesPaidContinuations P.core
  operands := preparedOperands P.core
  coordinate j := coordinate_heldInputs P j (sourcePlanPreserves _) (coordinateOperandMap P j).map.prepare_held
  monomial L γ := monomial_heldInputs L γ (monomialOperandMap L γ).map.prepare_held
  polynomial := by
    intro v s L W X p c context pick selected G
    apply polynomialKeepsHeld X p c context pick selected G (sourcePlanPreserves _)
    · intro R Q zeros kept
      exact PreparationKeepsHeld.demands (polyOrdinarySourceRequest_afterClosure_keepsHeld X p)
        (fun _ _ sub => sub) (fun _ => rfl) (zeros.of_core P.core) kept
    · intro R Q zeros kept
      exact frameJointRequest_heldDemandsKept X p (G ∘ pick) (G c) (zeros.of_core P.core) kept

#print axioms sourcePlanPreserves
#print axioms algebraItems

end Hilbert16.CleanRoom.Route
