import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.ChartRoomContinuation.CohortOccurrenceNative
import Hilbert16.ChartRoomContinuation.CohortOrdinaryOperandGerms
import Hilbert16.ChartRoomContinuation.CohortRecipeNativeOperands
import Hilbert16.ChartRoomContinuation.DisplayedMonomialRawGerms
import Hilbert16.CleanRoom.Tools.JointLawPolynomialOperandSampleGerms
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Local raw germs of retained cohort recipes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.PacketCalculus
  Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.OneRateLayers
  Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates
  Hilbert16.ExponentialMonomial Hilbert16.OrdinaryPacketPackages.FunctionSource

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}

local notation "Core" => PacketCore (FlagLift H.signature) H.signature H.ordinaryCount H.point

/-- Each retained formula has a local representative at a continued chart
mark when the old representative contains that same independent input.
Only nonterminal prefixes are used here. Source:
`04-calculus.tex:95–109,223–241,245–354,623–652,795–817`. -/
theorem RetainedCohortOperand.sampleGermCopies
    {P : AtomicFrameCohort X} (sources : AtomicFrameCohortConcretePlanSources P)
    {Q : Core} (retained : RetainedCohortOperand P Q)
    (old new : FlagLift H.signature) (x : ComplexSpace (H.ordinaryCount + H.freeCount))
    (inside : x ∈ flagLogDomain X.extension new) (sign : Bool) (j : Fin H.scaleCount)
    (α : Space j.val) : SampleGermCopies (Q.raw sign ⟨j.castSucc, α⟩) old new x := by
  induction retained generalizing α with
  | context =>
      exact cohortNativeOperand_sampleGermCopies sources (Or.inl rfl) sign ⟨j.castSucc, α⟩ old new x
  | original i =>
      exact cohortNativeOperand_sampleGermCopies sources (Or.inr ⟨i, rfl⟩) sign ⟨j.castSucc, α⟩ old new x
  | ordinary I =>
      exact literalOrdinaryOperand_sampleGermCopies X.field I sign ⟨j.castSucc, α⟩ old new x
        (cohortNativeOperand_sampleGermCopies sources (Or.inl rfl) sign ⟨j.castSucc, α⟩ old new x)
  | monomial C logs backgrounds γ coeff rep =>
      exact displayedMonomial_rawGermCopiesAt_of_chart X.packet.regular
        (logs.trans X.packet.logarithm_frame) (backgrounds.trans X.packet.backgroundAtlas_frame)
        γ coeff rep old new x inside sign ⟨j.castSucc, α⟩
  | polynomial A p _ copy =>
      change SampleGermCopies (polyOrdinaryTerminalRaw A p sign ⟨j.castSucc, α⟩) old new x
      rw [polyOrdinaryTerminalRaw_nonterminal A p sign _ j.isLt.ne]
      exact polyRawFamily_sampleGermCopies A p sign j.castSucc α old new x (fun β _ i => copy i β)
  | payload A p Z _ copy =>
      change SampleGermCopies (polyOrdinaryTerminalRaw A p sign ⟨j.castSucc, α⟩) old new x
      rw [polyOrdinaryTerminalRaw_nonterminal A p sign _ j.isLt.ne]
      exact polyRawFamily_sampleGermCopies A p sign j.castSucc α old new x (fun β _ i => copy i β)

#print axioms RetainedCohortOperand.sampleGermCopies

end Hilbert16.FramePolynomial.ChartRoomAssembly
