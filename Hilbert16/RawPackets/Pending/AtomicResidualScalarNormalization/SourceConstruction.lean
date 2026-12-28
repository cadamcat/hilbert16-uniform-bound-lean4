import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Atom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedRegime
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FramePolynomial.FinitePayloadLibraryData
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadAnchorLaws
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadLawSupplier
import Hilbert16.FramePolynomial.PayloadPacketOfData
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.MapRoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.PolynomialRoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.ProductData
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportDef
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.SourceAssembly
import Hilbert16.RawPackets.ResidualMonomialLibraries
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Tuple
/-! # Complete normalization and square sum on one retained source

Source: 03-separation.tex:91–112; 04-calculus.tex:245–354,407–429;
11-counting.tex:872–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FramePolynomial
open Hilbert16.TerminalModels.TerminalRecipe Hilbert16.FrameMaps
open Hilbert16.OneRateLayers.PathSupply Hilbert16.LocalElimination
variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence}

/-- The stored preparation first supplies complete normalization products,
then complete scalar data on those exact products. All libraries and sources
remain on the same original context. -/
theorem normalizationSource_of_roomTransport_with_laws
    (source : TerminalRawPacketData T)
    (hstates : ∀ h, ∃ R₀ : PacketRequest source.scaleCount source.ordinaryCount
        source.freeCount source.point,
      (source.context.data.availability.state h).request =
        (source.context.data.plan R₀).working)
    {β ι : Type} (Src : β → SeededFrameAtom source.context.core)
    {prepare : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {refines : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prepare R)} {W : ι → FrameAtom source.context.core}
    (L : FrameLibraryData source.context.data Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (index : Fin T.equationCount → ι)
    (index_core : ∀ j, (W (index j)).core = (source.raw j).core)
    (hp : PreparationDomainPullbacks source.context.core prepare)
    (ht : RoomTransport source.context.core prepare) :
    ∃ N : ScalarNormalizationSourceData source
        (.library hstates Src prepare refines W L index index_core),
      let D := N.normalization.scalar.data
      (CertifiedFamilyStartRestrictions source.context.data.uniform_forward_anchors →
        CertifiedFamilyStartRestrictions D.uniform_forward_anchors) ∧
      (CertifiedFamilyRebaseDomains source.context.data.uniform_forward_anchors →
        CertifiedFamilyRebaseDomains D.uniform_forward_anchors) ∧
      AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound ∧
      (FramePayloadLawOnLibrary L → ComplexDatumLaw N.normalization.scalar.core) := by
  classical
  obtain ⟨δ, hδ, Mon, coeff, rep, hformula, hroom, hunit, hpath, htransport, hconstant,
    hcore, hmap, hprep, hregime, hcert, prep₁, ref₁, hcert₁, hliteral₁, href₁,
    L₁, hcontext₁, hgrowth₁, hseeds₁, hold₁, hindex₁, hrecipes₁⟩ :=
    residualMonomialLibrary_exists source L index hp index_core
  let W₁ := Sum.elim W (fun j => residualMonomialAtom source j (Mon j))
  let B := frameMonomialTuple source δ Mon
  let p := frameMonomialPoly T.equationCount
  let idx := frameMonomialIndex index
  have ht₁ : RoomTransport source.context.core prep₁ := by
    rw [hliteral₁]
    exact roomTransport_finiteMaps T.equationCount prepare refines
      (fun j => (source.raw j).core) (fun j => (Mon j).core)
      (fun j => (Mon j).evaluationMap) (fun j => L.growthBound (index j)) ht hp hcert
  have words₁ : PreparationReadsWords prep₁ := by
    rw [hliteral₁]
    exact Hilbert16.FrameMaps.frameFiniteMapLibraryPreparation_readsWords T.equationCount prepareWords
      (fun j => (source.raw j).core) (fun j => (Mon j).core)
      (fun j => (Mon j).evaluationMap) (fun j => L.growthBound (index j))
  choose Z fits using fun j : Fin T.equationCount => polynomialLaterFit_exists prep₁ ref₁ ht₁ B (p j)
    (fun e => L₁.growthBound (idx e)) L₁.contextGrowthBound
  let productData := fun j => framePolyCutPayloadData source.context.data hstates Src prep₁ ref₁ W₁ L₁ words₁
    B idx hindex₁ (p j) (Z j) (fits j)
  let Pp := fun j => framePolyPayloadPacketOfData B (p j) (Z j) (productData j) (productData j).pathSupply
  obtain ⟨prep₂, ref₂, hcert₂, hliteral₂, href₂, L₂, hcontext₂, hgrowth₂, hseeds₂, hold₂, hnew₂, hrecipes₂⟩ :=
    frameLibrary_extend_polynomialPayloads_and_recipes T.equationCount L₁ hcert₁ B idx hindex₁ p Z
  have ht₂ : RoomTransport source.context.core prep₂ := by
    rw [hliteral₂]
    exact roomTransport_finitePolynomials B T.equationCount prep₁ ref₁ p
      (fun e => L₁.growthBound (idx e)) L₁.contextGrowthBound ht₁
  have words₂ : PreparationReadsWords prep₂ := by
    rw [hliteral₂]
    exact frameFinitePolynomialLibraryPreparation_readsWords B T.equationCount words₁
      (fun e => L₁.growthBound (idx e)) L₁.contextGrowthBound p
  let B₂ := polynomialFamilyTuple Pp
  let W₂ := Sum.elim W₁ (fun j => (Pp j).atom)
  have hindex₂ : ∀ j, (W₂ (Sum.inr j)).core = B₂.core j := fun _ => rfl
  obtain ⟨Z₂, fits₂⟩ := polynomialLaterFit_exists prep₂ ref₂ ht₂ B₂
    (squaresPolynomial T.equationCount) (fun j => L₂.growthBound (Sum.inr j)) L₂.contextGrowthBound
  let scalarData := framePolyCutPayloadData source.context.data hstates Src prep₂ ref₂ W₂ L₂ words₂
    B₂ Sum.inr hindex₂ (squaresPolynomial T.equationCount) Z₂ fits₂
  let Q := framePolyPayloadPacketOfData B₂ (squaresPolynomial T.equationCount) Z₂ scalarData scalarData.pathSupply
  obtain ⟨prep₃, ref₃, hcert₃, hliteral₃, href₃, L₃, hcontext₃, hgrowth₃, hseeds₃, hold₃, hnew₃⟩ :=
    frameLibrary_extend_polynomialPayloads 1 L₂ hcert₂ B₂ Sum.inr hindex₂
      (fun _ : Fin 1 => squaresPolynomial T.equationCount) (fun _ => Z₂)
  let normalized := normalizationSourceFromPackets source hstates Src L index index_core δ hδ Mon hunit
    L₁ href₁ Pp L₂ href₂ Q L₃ href₃
  refine ⟨normalized, ?_⟩
  change (CertifiedFamilyStartRestrictions source.context.data.uniform_forward_anchors →
      CertifiedFamilyStartRestrictions scalarData.uniform_forward_anchors) ∧
    (CertifiedFamilyRebaseDomains source.context.data.uniform_forward_anchors →
      CertifiedFamilyRebaseDomains scalarData.uniform_forward_anchors) ∧
    AvailabilityLabelGrowth scalarData.availability scalarData.uniform_forward_anchors.growthBound ∧
    (FramePayloadLawOnLibrary L →
      ComplexDatumLaw (framePolyPayloadCore B₂ (squaresPolynomial T.equationCount) Z₂))
  refine ⟨framePolyCutPayload_startRestrictions source.context.data hstates Src prep₂ ref₂ W₂ L₂ words₂
      B₂ Sum.inr hindex₂ _ Z₂ fits₂,
    framePolyCutPayload_rebaseDomains_onData source.context.data hstates Src prep₂ ref₂ W₂ L₂ words₂
      B₂ Sum.inr hindex₂ _ Z₂ fits₂,
    framePolyCutPayload_labelGrowth source.context.data hstates Src prep₂ ref₂ W₂ L₂ words₂
      B₂ Sum.inr hindex₂ _ Z₂ fits₂,
    ?_⟩
  rintro ⟨maps, context, contextEq, literal, normal, supplier⟩
  have retained := hrecipes₂ maps (hrecipes₁ maps normal literal)
  have context₂ := hcontext₂.trans (hcontext₁.trans contextEq)
  refine supplier hstates prep₂ ref₂ W₂ L₂ words₂ B₂ Sum.inr hindex₂ _ Z₂ fits₂ context₂ ?_
  intro e
  change LiteralSeedRecipe Src maps context (L₂.recipe (Sum.inr e))
  rw [← context₂]
  exact retained (Sum.inr e)

/-- The selected normalization keeps the anchor laws on the same scalar. -/
theorem normalizationSource_of_roomTransport_with_anchorLaws
    (source : TerminalRawPacketData T)
    (hstates : ∀ h, ∃ R₀ : PacketRequest source.scaleCount source.ordinaryCount
        source.freeCount source.point,
      (source.context.data.availability.state h).request =
        (source.context.data.plan R₀).working)
    {β ι : Type} (Src : β → SeededFrameAtom source.context.core)
    {prepare : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {refines : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prepare R)} {W : ι → FrameAtom source.context.core}
    (L : FrameLibraryData source.context.data Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (index : Fin T.equationCount → ι)
    (index_core : ∀ j, (W (index j)).core = (source.raw j).core)
    (hp : PreparationDomainPullbacks source.context.core prepare)
    (ht : RoomTransport source.context.core prepare) :
    ∃ N : ScalarNormalizationSourceData source
        (.library hstates Src prepare refines W L index index_core),
      let D := N.normalization.scalar.data
      (CertifiedFamilyStartRestrictions source.context.data.uniform_forward_anchors →
        CertifiedFamilyStartRestrictions D.uniform_forward_anchors) ∧
      (CertifiedFamilyRebaseDomains source.context.data.uniform_forward_anchors →
        CertifiedFamilyRebaseDomains D.uniform_forward_anchors) ∧
      AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound := by
  obtain ⟨N, starts, rebase, growth, _⟩ :=
    normalizationSource_of_roomTransport_with_laws source hstates Src L prepareWords index index_core hp ht
  exact ⟨N, starts, rebase, growth⟩

/-- Keep the selected normalization and scalar on the original library. -/
theorem normalizationSource_of_roomTransport
    (source : TerminalRawPacketData T)
    (hstates : ∀ h, ∃ R₀ : PacketRequest source.scaleCount source.ordinaryCount
        source.freeCount source.point,
      (source.context.data.availability.state h).request =
        (source.context.data.plan R₀).working)
    {β ι : Type} (Src : β → SeededFrameAtom source.context.core)
    {prepare : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {refines : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prepare R)} {W : ι → FrameAtom source.context.core}
    (L : FrameLibraryData source.context.data Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (index : Fin T.equationCount → ι)
    (index_core : ∀ j, (W (index j)).core = (source.raw j).core)
    (hp : PreparationDomainPullbacks source.context.core prepare)
    (ht : RoomTransport source.context.core prepare) :
    Nonempty (ScalarNormalizationSourceData source
      (.library hstates Src prepare refines W L index index_core)) := by
  obtain ⟨normalized, _⟩ :=
    normalizationSource_of_roomTransport_with_anchorLaws source hstates Src L prepareWords index index_core hp ht
  exact ⟨normalized⟩

#print axioms normalizationSource_of_roomTransport_with_laws
#print axioms normalizationSource_of_roomTransport_with_anchorLaws

end Hilbert16.RawPackets.ResidualNormalization
