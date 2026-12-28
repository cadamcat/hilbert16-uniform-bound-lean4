import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Realization
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.FramePolynomial.Plan
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OrdinaryDerivativeTaylor
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveAngularForwardDatum
/-! # Numerical replies for the fitted polynomial payload

The payload copies the context's numerical comparisons and reads its
chart-room predicate on the retyped tests. The original constructor
then supplies numerical replies at the same finite growth constants.
Source: `03-separation.tex:91–112,149–172`, `04-calculus.tex:46–77,110–122,245–313`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.CleanRoom Hilbert16.OneRateLayers Hilbert16.PacketCalculus

open private numericalReplies_of_testRooms from Hilbert16.TerminalAtlas.RootAdapter.Pending.OrdinaryDerivativeTaylor

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (D : PacketData C)
  (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
    (D.availability.state h).request = (D.plan R₀).working)
  {β : Type} (Src : β → SeededFrameAtom C)
  (prepare : PacketRequest m n k b → PacketRequest m n k b)
  (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
  (prepareWords : PreparationReadsWords prepare)
  (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
  (fit : FramePolyPayloadLaterFit prepare A p Z
    (fun e => L.growthBound (index e)) L.contextGrowthBound)

/-- At the exact fitted payload datum, numerical replies retain the
context's admission, family plans and source cuts. -/
theorem framePolyCutPayload_numericalReplies {chart : RealFlagCoordinates F n b}
    (E : FlagChartExtension chart)
    (rates : ∀ R, PlanRateGap (D.plan R).toQuantitativePacketPlan)
    (admission : ∀ R (κ : Type) (B : ControlledPacketTests F b (D.plan R).working κ),
      D.familyRooms R κ B ↔ ∀ i, ChartTestRooms E (B.test i)) :
    NumericalPlannedReplies (framePolyCutPayloadData D hstates Src prepare refines W L prepareWords
      A index hindex p Z fit) := by
  let datum := framePolyCutPayloadData D hstates Src prepare refines W L prepareWords A index hindex p Z fit
  let base (R : PacketRequest m n k b) :=
    framePolyBase prepare
      (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e))
        L.contextGrowthBound (framePolyControlPlan A p D R).working)) R
  have planRates : ∀ R, PlanRateGap (datum.plan R).toQuantitativePacketPlan := by
    intro R e member
    change e ∈ (D.plan (base R)).comparisons at member
    exact rates (base R) e member
  refine numericalReplies_of_testRooms datum planRates
    (fun _ _ tests => ∀ i, ChartTestRooms E (tests i)) ?_
  intro R κ B
  change D.familyRooms (base R) κ (frameTestsRetype
    (S := (framePolyControlPlan A p D R).working) (Q := (D.plan (base R)).working) B) ↔ _
  exact admission (base R) κ _

#print axioms framePolyCutPayload_numericalReplies

end Hilbert16.FramePolynomial
