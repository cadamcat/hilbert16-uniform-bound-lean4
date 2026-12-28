import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadLawSupplier
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.PreparedCohortRecipes
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.LocalElimination.Source.AtomicPayloadLawSupplier
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortFrameSelectionDomains
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFramePacketConstruction
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OriginalAtomicPayloadUniform
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
/-! # Uniform scalar data through the original atomic source

Finite extensions of the literal library use the original cohort's
prepared recipes and controlled tests. Their numerical replies and
continuation are selected together on the polynomial core.
Source: `04-calculus.tex:95–122,223–241,245–354`, `11-counting.tex:864–894`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.CleanRoom Hilbert16.LocalElimination Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {β : Type}

/-- The original cohort pays uniform estimates on each prepared
polynomial with literal recipes and the same context seed. -/
def FrameUniformPayloadSupply (D : PacketData C) (Src : β → SeededFrameAtom C)
    (maps : FrameRecipeMaps C) (context : β) : Prop :=
  ∀ (hstates : ∀ h, ∃ Q : PacketRequest m n k b,
        (D.availability.state h).request = (D.plan Q).working)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    {s : ℕ} (A : PacketTuple C s) (index : Fin s → ι)
    (hindex : ∀ j, (W (index j)).core = A.core j)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b),
    FramePolyPayloadLaterFit prepare A p Z (fun j => L.growthBound (index j)) L.contextGrowthBound →
    L.contextSource = context →
    (∀ e, LiteralSeedRecipe Src maps context (L.recipe (index e))) →
    UniformDatumLaw (framePolyPayloadCore A p Z)

end Hilbert16.FramePolynomial

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FramePolynomial
open Hilbert16.RawPackets Hilbert16.RawPacketCovers

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A}

/-- Retain the uniform supplier pointed to by the original literal
library, including its actual mapped operands and inverse monomials. -/
theorem atomicFrameConstruction_uniformPayloadSupplier
    (D : TerminalFrameAtomicPacketData A) (X : AtomicFrameContext H)
    (registered : X.RegisteredForward) (construction : AtomicFramePacketConstructionAt H D X) :
    ∃ (maps : FrameRecipeMaps D.context.core) (context : D.baseIndex),
      D.library.contextSource = context ∧ LiteralFrameLibrary maps D.library ∧
      (∀ i (M : ScaledEvaluationMap D.context.core (D.atomic i).core),
        D.atomic_source i = Sum.inr M → maps M.val) ∧
      NormalizationRecipeMaps D.context.core maps ∧
      FrameUniformPayloadSupply D.context.data D.base maps context := by
  obtain ⟨_, starts, rebases, _, P, sources, _, _, Y, source,
    _, _, _, hmaps, _, _, hraw, _, _, _, _, prepare, refines, L, _, _, _,
    hrecipe, hcontext, _, _, scale, free, ordinary, sig, point, _, tag, field, atoms,
    baseIndex, base, prep, href, libIndex, libPacket, lib, atomicSource, _⟩ := construction
  rcases D with ⟨scaleD, freeD, ordinaryD, sigD, pointD, coordinatesD, tagD, fieldD,
    contextFlagD, atomsD, atomFlagD, cutoffD, roomD, atlasD, backgroundD, logsD, liftD, domainD,
    statesD, baseIndexD, baseD, prepD, refinesD, libIndexD, libPacketD, libD, atomicSourceD,
    mapD, continuousD, inputD, selectedD, openD, referenceD, identityD, argumentsD, targetD,
    subseqD, monoD, hitD, retainedD, recoverD, recoveryD⟩
  dsimp only at scale free ordinary sig point tag field atoms baseIndex base prep href libIndex libPacket lib atomicSource
  subst scaleD freeD ordinaryD tagD baseIndexD libIndexD
  have signatureEq := eq_of_heq sig
  have pointEq := eq_of_heq point
  subst sigD pointD
  have fieldEq := eq_of_heq field
  subst fieldD
  have atomsEq : atomsD = fun i => (Y i).field := funext fun i => eq_of_heq (atoms i)
  subst atomsD
  have baseEq := eq_of_heq base
  have prepEq := eq_of_heq prep
  have packetEq := eq_of_heq libPacket
  subst baseD prepD libPacketD
  have libraryEq := eq_of_heq lib
  have atomicEq := eq_of_heq atomicSource
  subst libD atomicSourceD
  refine ⟨ChartRoomAssembly.PreparedCohortMap P, none, hcontext, ?_, ?_, ?_, ?_⟩
  · intro o
    rw [hrecipe o]
    exact LiteralSeedRecipe.base prepare refines o
  · intro i M selected
    exact Or.inl ⟨A.atom i, Y i, M, rfl, rfl, HEq.rfl, hmaps i M selected, hraw i⟩
  · intro B γ coeff rep formula
    exact Or.inr ⟨B, γ, coeff, rep, rfl, rfl, HEq.rfl, formula⟩
  · intro hstates working workingRefines ι W L' prepareWords s B index hindex p Z fit ctx recipes
    exact atomicFramePolyPayload_uniformDatumLaw P hstates working workingRefines W L' prepareWords
      B index hindex p Z fit sources registered.responseStartRestrictions starts rebases ⟨ctx, recipes⟩

#print axioms atomicFrameConstruction_uniformPayloadSupplier

end Hilbert16.LocalElimination
