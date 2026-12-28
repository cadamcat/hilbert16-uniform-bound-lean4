import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # The raw recipes of retained cohort operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.OneRateLayers
  Hilbert16.RawPacketCovers Hilbert16.ExponentialMonomial Hilbert16.OrdinaryPacketPackages.FunctionSource

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}

local notation "Core" => PacketCore (FlagLift H.signature) H.signature H.ordinaryCount H.point

/-- The retained formulas of an operand in the cohort. An ordinary leaf
uses the representative domains of the context cut by its ordinary
argument domain. Polynomial combinations retain the cores of their
leaves. Source: `04-calculus.tex:90–109,223–241,245–354,623–652`. -/
inductive RetainedCohortOperand (P : AtomicFrameCohort X) : Core → Prop where
  | context : RetainedCohortOperand P X.packet.core
  | original (i : P.Index) : RetainedCohortOperand P (P.member i).core
  | ordinary (I : Input H.ordinaryCount H.point) : RetainedCohortOperand P (I.core X.field)
  | monomial (C : Core) (logs : C.logarithm = X.packet.core.logarithm)
      (backgrounds : C.backgroundAtlas = X.packet.core.backgroundAtlas) (γ : Space H.scaleCount)
      (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
      (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i)) :
      RetainedCohortOperand P (displayedCore H.signature C γ coeff rep)
  | polynomial {s : ℕ} (A : PacketTuple X.packet.core s) (p : PacketPolynomial s)
      (leaves : ∀ i, RetainedCohortOperand P (A.core i)) :
      RetainedCohortOperand P (polyOrdinaryTerminalCore A p)
  | payload {s : ℕ} (A : PacketTuple X.packet.core s) (p : PacketPolynomial s)
      (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
      (leaves : ∀ i, RetainedCohortOperand P (A.core i)) :
      RetainedCohortOperand P (framePolyPayloadCore A p Z)

end Hilbert16.FramePolynomial.ChartRoomAssembly
