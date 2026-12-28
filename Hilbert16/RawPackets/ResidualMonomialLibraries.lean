import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCoherence
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedRegime
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadLawSupplier
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Tuple
/-! # Canonical monomials on one retained residual library

Source: 03-separation.tex:91–112; 04-calculus.tex:245–354,407–429;
11-counting.tex:871–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers Hilbert16.FrameMaps Hilbert16.FramePolynomial
open Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.TerminalModels.TerminalRecipe

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The displayed monomial retains its canonical Taylor unit, actual path
supply, original regime and preparation at the same chosen coefficients.
Source: 04-calculus.tex:315–354,407–429; 11-counting.tex:871–879. -/
theorem canonicalMonomial_with_sourcePreparation_and_formula (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m) :
    ∃ M : MonomialPacket C γ, M.core.realDomain = C.realDomain ∧
      M.formalUnit = taylorUnit C γ ∧
      HEq M.path_supply M.data.pathSupply ∧
      PreparedScaleLossTransport M.evaluationMap ∧
      ((∀ c r s, (C.cutoff c).value r = (C.cutoff c).value s) →
        ∀ c r s, (M.core.cutoff c).value r = (M.core.cutoff c).value s) ∧
      ∃ (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
        (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)),
        MonomialScaleFormula C scaleCoeff scaleRep ∧
        M.core = displayedCore F C γ scaleCoeff scaleRep ∧
        HEq M.evaluationMap (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep) ∧
        M.evaluationMap.prepare = displayedSourceRequest F C γ scaleCoeff scaleRep ∧
        HEq M.data.regime (displayedRegime F C γ scaleCoeff scaleRep D.regime) := by
  obtain ⟨scaleCoeff, scaleRep, formula⟩ := monomialScaleData_with_formula C γ
  let hav := monomialAvailability C D γ scaleCoeff scaleRep
  have hind := monomialIndependentTests C D D.availability γ scaleCoeff scaleRep
  obtain ⟨resp, hresp_tr, hresp_bg, hresp_gr⟩ :=
    displayedPlannedEstimates_exists C D γ scaleCoeff scaleRep
  let hdata : PacketData (displayedCore F C γ scaleCoeff scaleRep) :=
    { regime := displayedRegime F C γ scaleCoeff scaleRep D.regime,
      plan := displayedPlan F C γ scaleCoeff scaleRep D,
      coherenceOrder := 0,
      coherence := displayedCoherence F C γ scaleCoeff scaleRep D,
      familyRooms := displayedFamilyRooms C D γ scaleCoeff scaleRep,
      carrier := D.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl,
      familyReserve := fun R => D.familyReserve (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
      familyReserve_nonnegative := fun R => D.familyReserve_nonnegative (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
      familyRooms_angular := displayedFamilyRooms_angular C D γ scaleCoeff scaleRep,
      availability := hav,
      uniform_forward_anchors :=
        monomialUniformForwardAnchors C D γ scaleCoeff scaleRep,
      ordinary_room := fun R t ht =>
        displayedPlan_ordinary F C γ scaleCoeff scaleRep D R t ht,
      independent_tests := fun R targets => hind R targets
      planned_response := resp
      planned_transition := hresp_tr
      planned_background := hresp_bg
      planned_growth := hresp_gr }
  exact ⟨⟨displayedCore F C γ scaleCoeff scaleRep, hdata, hdata.pathSupply,
    displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep,
    displayedCore_freeDomain F C γ scaleCoeff scaleRep,
    displayedLateralCentralFormula F C γ scaleCoeff scaleRep,
    (fun x hx => displayedCore_real_identity F C γ scaleCoeff scaleRep x hx),
    taylorUnit C γ,
    taylorUnit_positive C γ,
    (fun sign => taylorUnit_constant C γ sign),
    (fun sign => displayedCore_formal F C γ scaleCoeff scaleRep sign)⟩, rfl, rfl, HEq.rfl,
    displayedMap_scaleTransport C γ scaleCoeff scaleRep, (fun h c r s => h c r s),
    scaleCoeff, scaleRep, formula, rfl, HEq.rfl, rfl, HEq.rfl⟩

/-- The canonical monomial retains the original preparation certificate. -/
theorem canonicalMonomial_with_sourcePreparation (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m) :
    ∃ M : MonomialPacket C γ, M.core.realDomain = C.realDomain ∧
      M.formalUnit = taylorUnit C γ ∧
      HEq M.path_supply M.data.pathSupply ∧
      PreparedScaleLossTransport M.evaluationMap ∧
      ((∀ c r s, (C.cutoff c).value r = (C.cutoff c).value s) →
        ∀ c r s, (M.core.cutoff c).value r = (M.core.cutoff c).value s) ∧
      ∃ (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
        (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)),
        M.core = displayedCore F C γ scaleCoeff scaleRep ∧
        HEq M.evaluationMap (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep) ∧
        M.evaluationMap.prepare = displayedSourceRequest F C γ scaleCoeff scaleRep ∧
        HEq M.data.regime (displayedRegime F C γ scaleCoeff scaleRep D.regime) := by
  obtain ⟨M, room, unit, paths, transport, cutoff, coeff, rep, _, core, map, prepare, regime⟩ :=
    canonicalMonomial_with_sourcePreparation_and_formula C D γ
  exact ⟨M, room, unit, paths, transport, cutoff, coeff, rep, core, map, prepare, regime⟩


/-- A selected monomial inherits the whole frame of its original residual. -/
def residualMonomialAtom {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    {γ : Space source.scaleCount} (j : Fin T.equationCount)
    (Mon : MonomialPacket (source.raw j).core γ) : FrameAtom source.context.core where
  core := Mon.core
  backgroundAtlas_frame := Mon.actual.restriction.backgroundAtlas.trans (source.backgroundAtlas j)
  background_frame := Mon.actual.restriction.background.trans (source.background j)
  logarithm_frame := Mon.actual.restriction.logarithm.trans (source.logarithm j)
  realLift_frame := Mon.actual.restriction.lift.trans (source.lift j)
  freeDomain_frame := Mon.free_domain.trans (source.free_domain j)

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
  {β ι : Type} {Src : β → SeededFrameAtom source.context.core}
  {prepare : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
    PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
  {refines : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
    R.Refines (prepare R)} {W : ι → FrameAtom source.context.core}
  (L : FrameLibraryData source.context.data Src prepare refines W)
  (index : Fin T.equationCount → ι)

/-- A common lower shift is chosen from the actual residual arrays before
the monomials. The original and monomial operands keep their exact packet
data and paths, and their one extended library retains its literal finite
preparation and all preceding source metadata. Fixed item-domain pullbacks
do not require a common return time or a room fit on independent choices.
Source: 03-separation.tex:91–112; 04-calculus.tex:245–354,407–429;
11-counting.tex:871–879. -/
def ResidualMonomialLibrary : Prop :=
  ∃ δ : Retest.FlagExponent source.scaleCount,
    (∀ (j : Fin T.equationCount) (sign : Bool) (ν : Retest.FlagExponent source.scaleCount),
      ν < δ → ((source.raw j).core.tree.array sign).coeff ν = 0) ∧
    ∃ (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
        (exponentCoordinates source.scaleCount (-δ)))
      (coeff : Fin T.equationCount → Bool → (j : Fin source.scaleCount) →
        LaterRate j → ComplexOrdinaryGerm source.point)
      (rep : ∀ e sign j i, OrdinaryCoefficient source.ordinaryCount source.point (coeff e sign j i)),
      (∀ j, MonomialScaleFormula (source.raw j).core (coeff j) (rep j)) ∧
      (∀ j, (Mon j).core.realDomain = (source.raw j).core.realDomain) ∧
      (∀ j, (Mon j).formalUnit = taylorUnit (source.raw j).core
        (exponentCoordinates source.scaleCount (-δ))) ∧
      (∀ j, HEq (Mon j).path_supply (Mon j).data.pathSupply) ∧
      (∀ j, PreparedScaleLossTransport (Mon j).evaluationMap) ∧
      (∀ j c r s, ((Mon j).core.cutoff c).value r = ((Mon j).core.cutoff c).value s) ∧
      (∀ j, (Mon j).core = displayedCore source.signature (source.raw j).core
        (exponentCoordinates source.scaleCount (-δ)) (coeff j) (rep j)) ∧
      (∀ j, HEq (Mon j).evaluationMap (displayedPreparedEvaluationMap source.signature
        (source.raw j).core (exponentCoordinates source.scaleCount (-δ)) (coeff j) (rep j))) ∧
      (∀ j, (Mon j).evaluationMap.prepare = displayedSourceRequest source.signature
        (source.raw j).core (exponentCoordinates source.scaleCount (-δ)) (coeff j) (rep j)) ∧
      (∀ j, HEq (Mon j).data.regime (displayedRegime source.signature (source.raw j).core
        (exponentCoordinates source.scaleCount (-δ)) (coeff j) (rep j) (source.raw j).data.regime)) ∧
      (∀ j, PreparationDomainPullbacks source.context.core (Mon j).evaluationMap.prepare) ∧
      ∃ (prepare' : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
          PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point)
        (refines' : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
          R.Refines (prepare' R)),
        PreparationDomainPullbacks source.context.core prepare' ∧
        prepare' = frameFiniteMapLibraryPreparation T.equationCount prepare
          (fun j => (source.raw j).core) (fun j => (Mon j).core)
          (fun j => (Mon j).evaluationMap) (fun j => L.growthBound (index j)) ∧
        (∀ R, (prepare R).Refines (prepare' R)) ∧
        ∃ L' : FrameLibraryData source.context.data Src prepare' refines'
            (Sum.elim W (fun j => residualMonomialAtom source j (Mon j))),
          L'.contextSource = L.contextSource ∧
          L'.contextGrowthBound = L.contextGrowthBound ∧
          L'.plannedSeeds = L.plannedSeeds ∧
          (∀ i, L'.growthBound (Sum.inl i) = L.growthBound i ∧
            (L'.recipe (Sum.inl i)).sourceCount = (L.recipe i).sourceCount ∧
            HEq (L'.recipe (Sum.inl i)).source (L.recipe i).source) ∧
          (∀ e, (Sum.elim W (fun j => residualMonomialAtom source j (Mon j))
              (frameMonomialIndex index e)).core = (frameMonomialTuple source δ Mon).core e) ∧
          ∀ maps, NormalizationRecipeMaps source.context.core maps → LiteralFrameLibrary maps L → LiteralFrameLibrary maps L'

/-- Extend the supplied residual library with its actual canonical inverse
monomials. Their domain certificates and the full tuple index are produced
from the same chosen maps; no desired lower shift or endpoint fit is assumed.
Source: 03-separation.tex:91–112; 04-calculus.tex:245–354,407–429;
11-counting.tex:871–879. -/
theorem residualMonomialLibrary_exists
    (hprepare : PreparationDomainPullbacks source.context.core prepare)
    (hindex : ∀ j, (W (index j)).core = (source.raw j).core) :
    ResidualMonomialLibrary source L index := by
  classical
  obtain ⟨δ, hδ⟩ := common_lower_bound_all source
  choose Mon hroom hunit hpath htransport hcutoff coeff rep hformula hcore hmap hprep hregime using
    fun j : Fin T.equationCount => canonicalMonomial_with_sourcePreparation_and_formula
      (source.raw j).core (source.raw j).data (exponentCoordinates source.scaleCount (-δ))
  have hcert : ∀ j, PreparationDomainPullbacks source.context.core (Mon j).evaluationMap.prepare := by
    intro j
    rw [hprep j]
    exact preparationDomainPullbacks_displayedMonomial _ _ (coeff j) (rep j)
  have hconstant : ∀ j c r s, ((Mon j).core.cutoff c).value r = ((Mon j).core.cutoff c).value s := by
    intro j
    apply hcutoff j
    rw [← hindex j]
    exact L.cutoff_values (index j)
  obtain ⟨prepare', refines', hcert', hliteral, href, L', hcontext, hgrowth, hseeds, hold, hrecipes⟩ :=
    frameLibrary_extend_maps_with_domainPullbacks_and_recipes T.equationCount L hprepare index
      (fun j => (source.raw j).core) hindex
      (fun j => residualMonomialAtom source j (Mon j)) (fun j => (Mon j).evaluationMap)
      htransport hcert hconstant
  refine ⟨δ, hδ, Mon, coeff, rep, hformula, hroom, hunit, hpath, htransport, hconstant,
    hcore, hmap, hprep, hregime, hcert, prepare', refines', hcert', hliteral, href,
    L', hcontext, hgrowth, hseeds, hold, ?_, ?_⟩
  · intro e
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective e
    rcases x with j | j
    · rw [frameMonomialTuple_core_inl]
      simpa only [frameMonomialIndex, Equiv.symm_apply_apply, Sum.elim_inl] using hindex j
    · rw [frameMonomialTuple_core_inr]
      simp only [frameMonomialIndex, Equiv.symm_apply_apply, Sum.elim_inr]
      rfl
  · intro maps normal literal
    apply hrecipes maps literal
    intro j
    exact normal.displayedMap (W (index j)) (exponentCoordinates source.scaleCount (-δ))
      (coeff j) (rep j) (hindex j) (hcore j) (hmap j) (hformula j)

end Hilbert16.RawPackets
