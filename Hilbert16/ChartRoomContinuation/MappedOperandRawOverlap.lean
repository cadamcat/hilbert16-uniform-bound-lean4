import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ChartRoomContinuation.DisplayedRawOverlap
import Hilbert16.ChartRoomContinuation.RawValuesOnOverlaps
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicConcreteCohortSourcePreparationDomains
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Raw values of the mapped atomic constructions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
  Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.ExponentialMonomial

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H}

private theorem monomialField_rawValuesAgree
    {γ : Space H.scaleCount} {M : MonomialPacket X.field.core γ}
    (J : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ M)
    (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
    (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i))
    (core : M.core = displayedCore H.signature X.field.core γ coeff rep) :
    ∀ sign α, RawValuesAgreeOnOverlaps (J.field.core.raw sign α) := by
  rw [J.core, core]
  exact displayedCore_rawValuesAgree X.packet.regular X.packet.logarithm_frame
    X.packet.backgroundAtlas_frame γ coeff rep

/-- In each mapped atomic construction, the actual raw representatives
agree wherever their domains overlap. Ordinary operations read the
ordinary argument, and polynomial combinations use the agreement of
their ordinary and monomial operands.
Source: `04-calculus.tex:95–109,223–241,245–354,623–652`, `11-counting.tex:838–879`. -/
theorem atomicMappedSource_rawValuesAgree
    {e : TerminalAtom T.call} {Y : AtomicMapAtom X.toMapContext e}
    (source : AtomicMapPreparation.Source H X.toMapContext e Y) :
    ∀ sign α, RawValuesAgreeOnOverlaps (Y.field.core.raw sign α) := by
  cases source with
  | coordinate data =>
    obtain ⟨s, leaf, p, _, _, _, _, body⟩ := data
    obtain ⟨_, _, core, _, _, _, _, _, leaves⟩ := body
    rw [core]
    change ∀ sign α, RawValuesAgreeOnOverlaps
      ((polyOrdinaryTerminalCore (literalPacketTuple leaf) p.complex).raw sign α)
    apply polyOrdinaryTerminalCore_rawValuesAgree
    intro i
    change ∀ sign α, RawValuesAgreeOnOverlaps ((leaf i).field.core.raw sign α)
    rcases leaves i with ordinary | monomial
    · obtain ⟨_, _, _, f, _, V, _, _, _, _, _, _, hf, h⟩ := ordinary
      exact ordinaryFunctionPacket_rawValuesAgree _ _ V f hf h.1
    · obtain ⟨γ, M, J, _, field, _, _, _, _, coeff, rep, core, _, _⟩ := monomial
      rw [← field]
      exact monomialField_rawValuesAgree J coeff rep core
  | affineExponential data =>
    obtain ⟨leaf, _, _, _, _, body⟩ := data
    obtain ⟨_, _, core, _, _, _, _, fields⟩ := body
    obtain ⟨γ, M, J, _, field, _, _, _, _, ordinary⟩ := fields
    obtain ⟨_, V, f, _, _, _, _, _, _, hf, ordinary, _, _, _, _, coeff, rep, displayed, _, _⟩ :=
      ordinary
    rw [core]
    change ∀ sign α, RawValuesAgreeOnOverlaps
      ((polyOrdinaryTerminalCore (literalPacketTuple leaf)
        ((.mul (.input 0) (.input 1) : RealPacketPolynomial 2).complex)).raw sign α)
    apply polyOrdinaryTerminalCore_rawValuesAgree
    intro i
    change ∀ sign α, RawValuesAgreeOnOverlaps ((leaf i).field.core.raw sign α)
    fin_cases i
    · change ∀ sign α, RawValuesAgreeOnOverlaps ((leaf 0).field.core.raw sign α)
      rw [← field]
      exact monomialField_rawValuesAgree J coeff rep displayed
    · exact ordinaryFunctionPacket_rawValuesAgree _ _ V f hf ordinary.1
  | boundedCall _ data =>
    obtain ⟨_, _, _, _, arguments⟩ := data
    obtain ⟨_, _, _, kernel⟩ := arguments
    obtain ⟨_, _, _, formula⟩ := kernel
    obtain ⟨_, _, _, ordinary⟩ := formula
    obtain ⟨_, g, _, _, _, _, extension⟩ := ordinary
    obtain ⟨_, V, _, _, _, _, _, hf, h⟩ := extension
    exact ordinaryFunctionPacket_rawValuesAgree _ _ V g hf h.1
  | ordinaryAnalytic data =>
    obtain ⟨_, _, _, _, arguments⟩ := data
    obtain ⟨args, _, _, _, extension⟩ := arguments
    obtain ⟨_, V, _, _, _, _, _, hf, h⟩ := extension
    exact ordinaryFunctionPacket_rawValuesAgree _ _ V _ hf h.1

/-- The selected mapped source supplies agreement for the same core that
is stored in the concrete cohort.
Source: `04-calculus.tex:223–241,245–354,623–652`, `11-counting.tex:838–879`. -/
theorem atomicMappedSourceCertificate_rawValuesAgree
    {P : AtomicFrameCohort X} {e : TerminalAtom T.call} {Y : AtomicFrameCohortAtom P e}
    {M : ScaledEvaluationMap X.field.core Y.field.core}
    (source : AtomicMappedSourceCertificate P Y M) :
    ∀ sign α, RawValuesAgreeOnOverlaps (Y.field.core.raw sign α) := by
  obtain ⟨_, Z, rfl, _, construction⟩ := source
  exact atomicMappedSource_rawValuesAgree construction

#print axioms atomicMappedSource_rawValuesAgree
#print axioms atomicMappedSourceCertificate_rawValuesAgree

end Hilbert16.FramePolynomial.ChartRoomAssembly
