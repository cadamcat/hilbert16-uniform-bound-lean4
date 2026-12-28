import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortMappedOrdinaryAvailability
import Hilbert16.ChartRoomContinuation.CohortRetainedOperandRecipe
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # The ordinary leaves of literal cohort recipes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.ExponentialMonomial Hilbert16.OrdinaryPacketPackages.FunctionSource

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

local notation "Core" => PacketCore (FlagLift H.signature) H.signature H.ordinaryCount H.point
local notation "OrdinaryInput" => Input H.ordinaryCount H.point

/-- The finite list records the literal ordinary inputs of a core's recipe.
The two polynomial constructors collect the ordinary inputs of their exact
operand tuples. Source: `04-calculus.tex:95–109,223–241,245–354,623–652`. -/
inductive CohortLiteralOrdinaryLeaves (P : AtomicFrameCohort X) : Core → List OrdinaryInput → Prop where
  | context : CohortLiteralOrdinaryLeaves P X.packet.core []
  | original (i : P.Index) : CohortLiteralOrdinaryLeaves P (P.member i).core []
  | ordinary (I : OrdinaryInput) : CohortLiteralOrdinaryLeaves P (I.core X.field) [I]
  | monomial (C : Core) (logs : C.logarithm = X.packet.core.logarithm)
      (backgrounds : C.backgroundAtlas = X.packet.core.backgroundAtlas) (γ : Space H.scaleCount)
      (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
      (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i)) :
      CohortLiteralOrdinaryLeaves P (displayedCore H.signature C γ coeff rep) []
  | polynomial {s : ℕ} (A : PacketTuple X.packet.core s) (p : PacketPolynomial s)
      (leaves : Fin s → List OrdinaryInput)
      (literal : ∀ i, CohortLiteralOrdinaryLeaves P (A.core i) (leaves i)) :
      CohortLiteralOrdinaryLeaves P (polyOrdinaryTerminalCore A p) (List.ofFn leaves).flatten
  | payload {s : ℕ} (A : PacketTuple X.packet.core s) (p : PacketPolynomial s)
      (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point) (leaves : Fin s → List OrdinaryInput)
      (literal : ∀ i, CohortLiteralOrdinaryLeaves P (A.core i) (leaves i)) :
      CohortLiteralOrdinaryLeaves P (framePolyPayloadCore A p Z) (List.ofFn leaves).flatten

/-- At the same independent point every ordinary leaf admits the new
context representative restricted to its own ordinary argument domain.
Source: `04-calculus.tex:95–109,223–241,623–652`. -/
theorem CohortLiteralOrdinaryLeaves.available {C : Core} {leaves : List OrdinaryInput}
    (_literal : CohortLiteralOrdinaryLeaves P C leaves)
    (sign : Bool) (label : PacketLabel H.scaleCount) (old new : FlagLift H.signature)
    (x : ComplexSpace (H.ordinaryCount + H.freeCount)) :
    ∀ I ∈ leaves, OrdinarySourceRawAvailability X.field.core (I.core X.field) sign label old new x := by
  intro I _
  exact literalOrdinaryOperand_rawAvailability X.field I sign label old new x

/-- Keep the same native, ordinary, displayed, or finite polynomial raw
recipe when forgetting the list of ordinary inputs. -/
theorem CohortLiteralOrdinaryLeaves.retained {C : Core} {leaves : List OrdinaryInput}
    (literal : CohortLiteralOrdinaryLeaves P C leaves) : RetainedCohortOperand P C := by
  induction literal with
  | context => exact .context
  | original i => exact .original i
  | ordinary I => exact .ordinary I
  | monomial C logs backgrounds γ coeff rep => exact .monomial C logs backgrounds γ coeff rep
  | polynomial A p _ _ ih => exact .polynomial A p ih
  | payload A p Z _ _ ih => exact .payload A p Z ih

/-- Read the finite list from the actual retained recipe, preserving the
ordinary inputs through both polynomial constructions. -/
theorem RetainedCohortOperand.literalOrdinaryLeaves {C : Core} (retained : RetainedCohortOperand P C) :
    ∃ leaves, CohortLiteralOrdinaryLeaves P C leaves := by
  classical
  induction retained with
  | context => exact ⟨[], .context⟩
  | original i => exact ⟨[], .original i⟩
  | ordinary I => exact ⟨[I], .ordinary I⟩
  | monomial C logs backgrounds γ coeff rep => exact ⟨[], .monomial C logs backgrounds γ coeff rep⟩
  | polynomial A p _ ih =>
      choose leaves literal using ih
      exact ⟨_, .polynomial A p leaves literal⟩
  | payload A p Z _ ih =>
      choose leaves literal using ih
      exact ⟨_, .payload A p Z leaves literal⟩

#print axioms CohortLiteralOrdinaryLeaves.available
#print axioms CohortLiteralOrdinaryLeaves.retained
#print axioms RetainedCohortOperand.literalOrdinaryLeaves

end Hilbert16.FramePolynomial.ChartRoomAssembly
