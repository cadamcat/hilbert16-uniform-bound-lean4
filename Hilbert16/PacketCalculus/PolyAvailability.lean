import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.EnteringExceptionalFringe
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolyInputSourceRemainders
import Hilbert16.PacketCalculus.Pending.PolyMapShape
import Hilbert16.PacketCalculus.Pending.PolyPrepareKeepsIn
import Hilbert16.PacketCalculus.Pending.PolyPrepareRoomFit
import Hilbert16.PacketCalculus.Pending.PolyRawJoinLoss
import Hilbert16.PacketCalculus.Pending.PolyRawSources
import Hilbert16.PacketCalculus.Pending.PolyRawTransitions
import Hilbert16.PacketCalculus.Pending.PolySideNeedRaise
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceExpansionGrowth
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.Pending.PolyTerminalChildrenWeighted
import Hilbert16.PacketCalculus.Pending.SourceChildPairWeighted
import Hilbert16.PacketCalculus.Pending.SourceControlRootTransitions
import Hilbert16.PacketCalculus.Pending.SourceFactorRemainderProducts
import Hilbert16.PacketCalculus.Pending.SourceNonterminalExpansionProduct
import Hilbert16.PacketCalculus.Pending.SourceNonterminalFactorErrorBound
import Hilbert16.PacketCalculus.Pending.SourceNonterminalOmittedPairBound
import Hilbert16.PacketCalculus.Pending.SourceNonterminalProductBound
import Hilbert16.PacketCalculus.Pending.SourceNonterminalProductRemainder
import Hilbert16.PacketCalculus.Pending.SourceNonterminalProductRetained
import Hilbert16.PacketCalculus.Pending.SourcePairFiniteBounds
import Hilbert16.PacketCalculus.Pending.SourcePairJetBounds
import Hilbert16.PacketCalculus.Pending.SourceParentGrowth
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductFiniteBounds
import Hilbert16.PacketCalculus.Pending.SourceProductOmittedGap
import Hilbert16.PacketCalculus.Pending.SourceProductRegroup
import Hilbert16.PacketCalculus.Pending.SourceRemainderAdd
import Hilbert16.PacketCalculus.Pending.SourceRemainderConstant
import Hilbert16.PacketCalculus.Pending.SourceRemainderInduction
import Hilbert16.PacketCalculus.Pending.SourceRemainderInput
import Hilbert16.PacketCalculus.Pending.SourceRemainderMul
import Hilbert16.PacketCalculus.Pending.SourceTerminalExpansionProduct
import Hilbert16.PacketCalculus.Pending.SourceTerminalFactorErrorBound
import Hilbert16.PacketCalculus.Pending.SourceTerminalOmittedPairBound
import Hilbert16.PacketCalculus.Pending.SourceTerminalProductBound
import Hilbert16.PacketCalculus.Pending.SourceTerminalProductRemainder
import Hilbert16.PacketCalculus.Pending.SourceTerminalProductRetained
import Hilbert16.PacketCalculus.Pending.TerminalPairJetBounds
import Hilbert16.PacketCalculus.Pending.WeightedSourceExpansionProduct
import Hilbert16.PacketCalculus.Pending.WordPairExchange
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyBounds
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PolynomialMapCoverage
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PolynomialPreparationKeepsHeld
import Hilbert16.PacketCalculus.PolynomialTransitionOrigins
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PreparationRooms.Kept
/-!
# Output bounds of the polynomial packet from the base bounds
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section Leaves

variable (A : LooseSourceTuple C s) (p : PacketPolynomial s)

/-- The raw-side input of the polynomial bounds from the raw growth (with safe
columns), the transitions and the sources, on the concatenated threshold.
Source: 04-calculus.tex:245–313,407–452. -/
theorem polyRawInput_of_growth {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight)
    (hgrowth : PolyRawGrowth A p h_src ι A_base E_base B_base) :
    Nonempty (PolyRawInput A.toPacketTuple A.evaluationMap p h_src ι A_base E_base B_base) := by
  obtain ⟨Hg, Kg, hgexp, reads, hg, hgs, hgc⟩ := hgrowth.growth
  obtain ⟨Ht, Kt, htexp, htr⟩ := polyRawTransitions_exists A p h_src ι A_base E_base B_base K hG hside
  obtain ⟨kappa, offset, hkappa, hoffset, hL, hLJ⟩ :=
    polyRawLoss_join_exists A p h_src ι A_base E_base B_base K hG hside
  obtain ⟨Hs, hsexp, hsrc⟩ := polyRawSources_exists A p h_src ι A_base E_base B_base K
    hkappa hoffset hL hLJ hG hside
  let H : RateThreshold m := ⟨Hg.comparisons ++ Ht.comparisons ++ Hs.comparisons⟩
  have rg : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → Hg.Ready P u :=
    fun h e he => h e (List.mem_append_left _ (List.mem_append_left _ he))
  have rt : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → Ht.Ready P u :=
    fun h e he => h e (List.mem_append_left _ (List.mem_append_right _ he))
  have hexp : ∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hgexp e he
      · exact htexp e he
    · exact hsexp e he
  obtain ⟨S⟩ := hsrc H (fun e he => List.mem_append_right _ he) hexp
  let C_raw : ℝ := max Kg S.prefactorBound
  have hKg : Kg ≤ C_raw := le_max_left _ _
  have hscale : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((A_base.test i).geometry.room sign j).domain →
      0 ≤ (((A_base.test i).geometry.determination sign j).scale j z).re :=
    fun i sign j z hz => ((A_base.test i).geometry.scale_re_positive le_rfl hz).le
  exact ⟨{ rawThreshold := H
           rawThreshold_expressions := hexp
           operandCoverage := fun i z hz => reads i z ⟨hz.1, rg hz.2⟩
           C_raw := C_raw
           raw_growth := fun i sign j α w hw z hz _ hr use =>
             (hg i sign j α w hw z hz ⟨hr.1, rg hr.2⟩ use).trans
               (add_le_add (mul_le_mul_of_nonneg_right hKg (hscale i sign j z hz.1))
                 (mul_le_mul_of_nonneg_right hKg
                   ((A_base.test i).path.enteringExceptional_nonnegative j)))
           raw_side_growth := fun i sign j α w hw z hz _ hr use =>
             (hgs i sign j α w hw z hz ⟨hr.1, rg hr.2⟩ use).trans
               (mul_le_mul_of_nonneg_right hKg (hscale i sign j z hz.1))
           raw_column_growth := fun i u hcol =>
             ⟨fun sign j α w hw z hz hzu _ hr use =>
               ((hgc i u hcol).1 sign j α w hw z hz hzu ⟨hr.1, rg hr.2⟩ use).trans
                 (mul_le_mul_of_nonneg_right hKg (hscale i sign j z hz.1)),
              fun sign j hj α hineq w hw z hzc hzd _ hr use hwin =>
               ((hgc i u hcol).2 sign j hj α hineq w hw z hzc hzd ⟨hr.1, rg hr.2⟩ use hwin).trans
                 (mul_le_mul_of_nonneg_right hKg (hscale i sign j z hzd))⟩
           C_tr := Kt
           transition_bound := fun t ht i w hw z hz hrB hr =>
             htr t ht i w hw z hz ⟨⟨hr.1, hrB⟩, reads i z ⟨hr.1, rg hr.2⟩⟩ (rt hr.2)
           rawSources := S.rawSources
           rawSourceCount := S.rawSourceCount
           rawSource_count := S.rawSource_count
           rawSourcePrecision := S.rawSourcePrecision
           rawSourcePrecision_positive := S.rawSourcePrecision_positive
           rawSource_precision := S.rawSource_precision
           rawSource_cost_lower := S.rawSource_cost_lower
           rawSource_prefactor := fun i sign j s α ha w hw d q =>
             (S.rawSource_prefactor i sign j s α ha w hw d q).trans (le_max_right _ _)
           lossFactor := kappa
           lossOffset := offset
           lossFactor_nonnegative := hkappa
           lossOffset_nonnegative := hoffset
           raw_loss := hL
           raw_join_loss := hLJ
           joinReserve := S.joinReserve
           joinReserve_base := S.joinReserve_base
           joinReserve_lt_one := S.joinReserve_lt_one
           rawSource_losses := S.rawSource_losses
           rawSource_base := S.rawSource_base
           rawSource_join_base := S.rawSource_join_base }⟩

/-- The raw-side input of the polynomial bounds. -/
theorem polyRawInput_exists {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    Nonempty (PolyRawInput A.toPacketTuple A.evaluationMap p h_src ι A_base E_base B_base) :=
  polyRawInput_of_growth A p h_src ι A_base E_base B_base K hG hside
    (polyRawGrowth_exists A p h_src ι A_base E_base B_base K hG hside)

/-- Differentiated bounds of the polynomial evaluations from the base bounds.
Source: 04-calculus.tex:245–313,407–452. -/
theorem polyOrdinaryBoundsOfBase :
    PreparedBoundsTransport (polyOrdinaryEvaluationMap A p).prepare
      (polyOrdinaryEvaluationMap A p).refines (polyOrdinaryEvaluationMap A p).evaluateOn
      (polySideNeed A p) := by
  intro ι R O hPO A_base E_base K B hG hside
  obtain ⟨H⟩ := polyRawInput_exists A p hPO ι A_base E_base B K hG hside
  exact ⟨polyDifferentiatedBoundsOfBase A.toPacketTuple A.evaluationMap p hPO ι A_base E_base B H,
    polyDifferentiatedBoundsOfBase_output A.toPacketTuple A.evaluationMap p hPO ι A_base E_base B H⟩

end Leaves

/-- At each input leaf the polynomial recursion requests a finite
list of prefixes at the original band. The preparations for the
individual coordinates act on that common finite request.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:245–285,291–313`. -/
theorem polyOrdinaryEvaluationMap_transitions (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (L R : PacketRequest m n k b) :
    TransitionOrigins L.transitions R.transitions
      ((polyOrdinaryEvaluationMap A p).prepare L).transitions
      ((polyOrdinaryEvaluationMap A p).prepare R).transitions := by
  let src (X : PacketRequest m n k b) :=
    polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p X)
  have common : TransitionOrigins L.transitions R.transitions
      (src L).transitions (src R).transitions :=
    polySourceRequest_transitions A.toPacketTuple p L R
  exact common.append (TransitionOrigins.family (List.finRange s)
    (fun i => ((A.evaluationMap i).prepare (src L)).transitions)
    (fun i => ((A.evaluationMap i).prepare (src R)).transitions)
    (fun i => common.trans ((A.evaluationMap i).prepare_transitions _ _)))

/-- The evaluation map of the polynomial packet, with its transports.
Source: 04-calculus.tex:95–127,245–313. -/
def polyOrdinaryFullMap (A : LooseSourceTuple C s) (p : PacketPolynomial s) :
    LooseEvaluationMap C (polyOrdinaryTerminalCore A.toPacketTuple p) :=
  (polyOrdinaryEvaluationMap A p).toLoose
    (polyOrdinaryEvaluationMap_coverage A p (fun i => (A.evaluationMap i).coverage))
    (polyGrowthTransport A p)
    (polyGrowthTransport_raiseSideWeight A p)
    (polyOrdinaryMap_growthControlInvariant A p fun i => (A.evaluationMap i).growthControlInvariant)
    (polySideNeed A p)
    (polySideNeed_raiseSideWeight A p)
    (polyOrdinaryEvaluationMap_transitions A p)
    (polyOrdinaryEvaluationMap_keepsHeld A p)
    (polyOrdinaryEvaluationMap_growthExtension A p)
    (polyOrdinaryEvaluationMap_raiseSideWeight A p)
    (polyOrdinaryGrowthOfBase A p) (polyOrdinaryBoundsOfBase A p)
    (polyOrdinaryEvaluationMap_roomFit A p)
    (polyOrdinaryEvaluationMap_keepsIn A p (fun e => (A.evaluationMap e).prepare_keepsIn))

/-- The prepared evaluation map of the polynomial packet, when the input
preparations keep all controls.
Source: 04-calculus.tex:95–127,245–313. -/
def polyOrdinaryPreparedMap (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (hsame : ∀ i (R : PacketRequest m n k b), ((A.evaluationMap i).prepare R).ControlsSame R)
    (hinv : ∀ (i : Fin s) (L L' : PacketRequest m n k b), L.SameGrowthShape L' →
      (∀ K, (A.evaluationMap i).growthTransport L K = (A.evaluationMap i).growthTransport L' K) ∧
        ((A.evaluationMap i).prepare L).SameGrowthShape ((A.evaluationMap i).prepare L')) :
    PreparedPacketEvaluationMap C (polyOrdinaryTerminalCore A.toPacketTuple p) :=
  (polyOrdinaryEvaluationMap A p).toMap
    (polyOrdinaryEvaluationMap_coverage A p (fun i => (A.evaluationMap i).coverage))
    (polyOrdinaryEvaluationMap_controlsSame A p hsame)
    (polyGrowthTransport A p)
    (polyGrowthTransport_raiseSideWeight A p) (polyOrdinaryMap_growthControlInvariant A p hinv)
    (polySideNeed A p)
    (polySideNeed_raiseSideWeight A p)
    (polyOrdinaryEvaluationMap_transitions A p)
    (polyOrdinaryEvaluationMap_keepsHeld A p)
    (polyOrdinaryEvaluationMap_growthExtension A p)
    (polyOrdinaryEvaluationMap_raiseSideWeight A p)
    (polyOrdinaryGrowthOfBase A p) (polyOrdinaryBoundsOfBase A p)
    (polyOrdinaryEvaluationMap_roomFit A p)
    (polyOrdinaryEvaluationMap_keepsIn A p (fun e => (A.evaluationMap e).prepare_keepsIn))

section Plan

variable (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (D : PacketData C)

/-- The control request of the plan. -/
abbrev polySrc (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (polyControlPlan A p D R).working

/-- The prepared control request. -/
abbrev polyPrep (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare (polySrc A p D R)

/-- The side weight by which the control request is raised. -/
abbrev polyRaise (R : PacketRequest m n k b) : ℝ :=
  polySideNeed (polySourceTuple A evalMap) p (polySrc A p D R)
    (D.uniform_forward_anchors.growthBound (polyPrep A evalMap p D R))

theorem polyPrep_refines_base (R : PacketRequest m n k b) :
    (polyPrep A evalMap p D R).Refines (polyBaseRequest A evalMap p D R) :=
  (polyPrepared_growthExtension_base A evalMap p D R).refines

theorem polyPrep_raised (R : PacketRequest m n k b) :
    (polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare
        ((polySrc A p D R).raiseSideWeight (polyRaise A evalMap p D R)) =
      polyBaseRequest A evalMap p D R :=
  polyOrdinaryEvaluationMap_raiseSideWeight _ p _ _

theorem polyPreparedPlan_working (R : PacketRequest m n k b) :
    (polyPreparedPlan A evalMap p D R).working =
      (polySrc A p D R).overlay (D.plan (polyBaseRequest A evalMap p D R)).working := rfl

/-- The control request lists the fixed zero items of the core. -/
theorem polySrc_zeros (R : PacketRequest m n k b) : ListsFixedZeros C (polySrc A p D R) :=
  listsFixedZeros_polyControlWorking A p D R

/-- Requests are growth extensions of their control requests. -/
theorem polySrc_growthExtension (R : PacketRequest m n k b) :
    R.GrowthExtension (polySrc A p D R) :=
  let h := polyControlWorking_controlsSame A p D R
  ⟨(polyControlPlan A p D R).refines, h.retainedJoins, h.derivatives.symm.subset,
    h.maximumJoinEpsilon,
    h.normalizations, h.jetOrder, h.taylorOrder, h.backstep, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant⟩

end Plan

/-- Raising the side weight keeps refinement. -/
theorem PacketRequest.Refines.raiseSideWeight {L R : PacketRequest m n k b} (h : L.Refines R)
    (W : ℝ) : (L.raiseSideWeight W).Refines (R.raiseSideWeight W) := by
  rcases h with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩
  exact ⟨hl, hj, hd, hu, max_le_max hw le_rfl, he, ht, hn, hjet, hT, hb, hs, hg, hreq⟩

section History

variable (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (D : PacketData C)

/-- The raised control request at which the transports are applied. -/
abbrev polyRaised (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (polySrc A p D R).raiseSideWeight (polyRaise A evalMap p D R)

/-- The raised control request of the plan is the raised demand of its control request. -/
theorem polyRaised_eq_demand (R : PacketRequest m n k b) :
    polyRaised A evalMap p D R = polyDemand A evalMap p D (polySrc A p D R) := rfl

/-- Selected history state of the polynomial plan. Its `request` is the control demand already
chosen: the control request of the plan for an initial family, and the later request itself
after a step (later steps run no plan). It lists the fixed zero items of the core. The base
history refines the prepared raised demand, with the growth of the prepared labels on the base
state at the base growth bound.
Source: 04-calculus.tex:245–313,300–310; 03-separation.tex:1148–1166,1211–1287. -/
structure PolyHistory where
  request : PacketRequest m n k b
  zeros : ListsFixedZeros C request
  baseHistory : D.availability.History
  prep_refines : ((polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare
    (polyDemand A evalMap p D request)).Refines (D.availability.state baseHistory).request
  joins_eq : (D.availability.state baseHistory).request.retainedJoins = request.retainedJoins
  growth : PacketLabelGrowth (D.availability.state baseHistory).family
    (D.availability.state baseHistory).evaluation
    ((polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare (polyDemand A evalMap p D request))
    (D.uniform_forward_anchors.growthBound (polyDemandPrep A evalMap p request))

variable {A evalMap p D}

namespace PolyHistory

abbrev M (_h : PolyHistory A evalMap p D) := polyOrdinaryFullMap (polySourceTuple A evalMap) p

def workingRequest (h : PolyHistory A evalMap p D) : PacketRequest m n k b :=
  (polyDemand A evalMap p D h.request).overlay (D.availability.state h.baseHistory).request

def family (h : PolyHistory A evalMap p D) : ControlledPacketTests F b h.workingRequest Unit :=
  (D.availability.state h.baseHistory).family.weaken
    (PacketRequest.overlay_refines_right ((h.M.refines _).trans h.prep_refines)) rfl

def evaluation (h : PolyHistory A evalMap p D) :
    ∀ u, PacketEvaluation (polyOrdinaryTerminalCore A p) (h.family.test u) :=
  fun u => h.M.evaluateOverlay h.prep_refines ((D.availability.state h.baseHistory).evaluation u)

theorem side (h : PolyHistory A evalMap p D) :
    h.M.sideNeed (polyDemand A evalMap p D h.request)
        (D.uniform_forward_anchors.growthBound (polyDemandPrep A evalMap p h.request)) ≤
      (polyDemand A evalMap p D h.request).minimumSideWeight := by
  change polySideNeed (polySourceTuple A evalMap) p (polyDemand A evalMap p D h.request) _ ≤
    max h.request.minimumSideWeight (polyDemandRaise A evalMap p D h.request)
  rw [polySideNeed_raiseSideWeight]
  exact le_max_right _ _

/-- The state of a polynomial history, with bounds from the bounds transport. -/
def state (h : PolyHistory A evalMap p D) : PacketPathState (polyOrdinaryTerminalCore A p) where
  request := h.workingRequest
  family := h.family
  evaluation := h.evaluation
  bounds := (h.M.boundsOfBase Unit _ _ h.prep_refines (D.availability.state h.baseHistory).family
    (D.availability.state h.baseHistory).evaluation _ (D.availability.state h.baseHistory).bounds
    h.growth h.side).choose

theorem room (h : PolyHistory A evalMap p D) (sign : Bool) (j : Fin m) :
    (h.state.family.test ()).geometry.room sign j =
      ((D.availability.state h.baseHistory).family.test ()).geometry.room sign j :=
  ((D.availability.state h.baseHistory).family.test ()).weaken_room_of_backstep
    (PacketRequest.overlay_refines_right ((h.M.refines _).trans h.prep_refines)) rfl sign j

end PolyHistory

theorem polyRaisedPrep_eq (R : PacketRequest m n k b) :
    (polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare (polyRaised A evalMap p D R) =
      (polyPrep A evalMap p D R).raiseSideWeight (polyRaise A evalMap p D R) :=
  polyOrdinaryEvaluationMap_raiseSideWeight _ p _ _

theorem polyDemandPrep_eq (K : PacketRequest m n k b) :
    (polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare (polyDemand A evalMap p D K) =
      (polyDemandPrep A evalMap p K).raiseSideWeight (polyDemandRaise A evalMap p D K) :=
  polyOrdinaryEvaluationMap_raiseSideWeight _ p _ _

theorem polyDemandPrep_growthExtension_next (Q R' : PacketRequest m n k b) :
    ((polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare
      (polyDemand A evalMap p D R')).GrowthExtension
        (polyNextRequest (A := A) (evalMap := evalMap) (p := p) (D := D) Q R') := by
  rw [polyDemandPrep_eq]
  exact ⟨PacketRequest.Refines.raiseSideWeight (laterWordRequestJoin_refines_right Q _) _,
    rfl, Finset.subset_union_right, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem polyRaised_refines (R : PacketRequest m n k b) :
    R.Refines (polyRaised A evalMap p D R) :=
  (polyControlPlan A p D R).refines.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines

theorem polyRaised_growthExtension (R : PacketRequest m n k b) :
    R.GrowthExtension (polyRaised A evalMap p D R) :=
  (polySrc_growthExtension A p D R).trans (PacketRequest.growthExtension_raiseSideWeight _ _)

theorem polyDemand_growthExtension (K : PacketRequest m n k b) :
    K.GrowthExtension (polyDemand A evalMap p D K) :=
  PacketRequest.growthExtension_raiseSideWeight _ _

theorem polyDemand_refines (K : PacketRequest m n k b) :
    K.Refines (polyDemand A evalMap p D K) :=
  (polyDemand_growthExtension K).refines

theorem polyNextRequest_laterExtension (h : PolyHistory A evalMap p D)
    (R' : PacketRequest m n k b) (hr : LaterRequestExtension h.workingRequest R') :
    LaterRequestExtension (D.availability.state h.baseHistory).request
      (polyNextRequest (A := A) (evalMap := evalMap) (p := p) (D := D)
        (D.availability.state h.baseHistory).request R') := by
  have h0 := LaterRequestExtension.of_controlsLoose
    (PacketRequest.overlay_controls (polyDemand A evalMap p D h.request)
      (D.availability.state h.baseHistory).request)
    ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).controlsLoose R') hr
    ((h.M.prepare_transitions R' (polyDemand A evalMap p D h.request)).keeps (P := h.workingRequest) (P' := R')
      hr.2.2.2.2.2.2 Finset.Subset.rfl h.prep_refines.2.2.2.2.2.2.1)
  exact ⟨h0.1.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines, h0.2⟩

/-- The working request of a history lists the fixed zero items. -/
theorem PolyHistory.workingRequest_zeros (h : PolyHistory A evalMap p D) :
    ListsFixedZeros C h.workingRequest := ⟨h.zeros.1, h.zeros.2⟩

/-- The base history of a polynomial history pays the words, items and
entering prefixes of the next native request.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem polyNextPreparedDemands {A : PacketTuple C s}
    {evalMap : ∀ i, LooseEvaluationMap C (A.core i)} {p : PacketPolynomial s} {D : PacketData C}
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) (h : PolyHistory A evalMap p D) (R' : PacketRequest m n k b)
    (kept : HeldDemandsKept h.workingRequest R') :
    let base := (D.availability.state h.baseHistory).request
    HeldDemandsKept base
      (polyNextRequest (A := A) (evalMap := evalMap) (p := p) (D := D) base R') :=
  polyNextRequest_held reads h.prep_refines h.zeros kept

/-- One later step of a polynomial history. -/
def polyHistoryNext
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (h : PolyHistory A evalMap p D) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept h.workingRequest R') : PolyHistory A evalMap p D :=
  let V := D.availability
  let Q := (V.state h.baseHistory).request
  let hr_base := polyNextRequest_laterExtension h R' hr
  let nativeDemands := polyNextPreparedDemands reads h R' words
  let b' := V.next h.baseHistory _ hr_base nativeDemands
  { request := R'
    zeros := h.workingRequest_zeros.mono hr.1
    baseHistory := b'
    prep_refines := (polyDemandPrep_growthExtension_next Q R').refines.trans
      (V.requested h.baseHistory _ hr_base nativeDemands)
    joins_eq := (V.extension_joins h.baseHistory _ hr_base nativeDemands).trans
      ((laterWordRequestJoin_retainedJoins Q _).trans
        ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).controlsLoose R').retainedJoins)
    growth := by
      have hg := D.uniform_forward_anchors.next_growth h.baseHistory _ hr_base nativeDemands _
        (polyPrep_growthExtension_next (A := A) (evalMap := evalMap) (p := p) (D := D) Q R')
      rw [polyDemandPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight hg }

/-- Produced base anchor families at the raised base request, with polynomial
histories over their base histories. -/
theorem polyProducedHistories (R : PacketRequest m n k b)
    (T : PacketTargets (polyOrdinaryTerminalCore A p) (polyPreparedPlan A evalMap p D R).working)
    (pd : ℕ) (Mc : Fin pd → Fin n → ℝ)
    (hT : ∀ q, OrdinaryConstraint b Mc (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (I_C : IndependentAnchorTests
        (T.ofRestrictionSmaller (polyOrdinaryCentralOperation A p).restriction
          (show ((polySrc A p D R).overlay (D.plan (polyBaseRequest A evalMap p D R)).working).ordinary.smaller ⊆
            (D.plan (polyBaseRequest A evalMap p D R)).working.ordinary.smaller from Set.Subset.rfl))
        (D.plan (polyBaseRequest A evalMap p D R)).comparisons)
      (history : ℕ → PolyHistory A evalMap p D),
      Nonempty (OrdinaryAnchorProfileData I_C) ∧
      (∀ q z, OrdinaryConstraint b Mc ((I_C.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I_C.family I_C.evaluation) ∧
      Nonempty (UniformAnchorGeometry I_C) ∧ I_C.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I_C.family.test q).geometry.commonStart < u →
        (I_C.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I_C.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension (polyBaseRequest A evalMap p D R) →
        PacketLabelGrowth I_C.family I_C.evaluation L (D.uniform_forward_anchors.growthBound L)) ∧
      ∀ q, (history q).request = polySrc A p D R ∧
        (D.availability.state (history q).baseHistory).request =
          (D.plan (polyBaseRequest A evalMap p D R)).working ∧
        HEq ((D.availability.state (history q).baseHistory).family.test ()) (I_C.family.test q) ∧
        ((D.availability.state (history q).baseHistory).evaluation ()).lift =
          (I_C.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension (polyBaseRequest A evalMap p D R) →
          PacketLabelGrowth (D.availability.state (history q).baseHistory).family
            (D.availability.state (history q).baseHistory).evaluation L
            (D.uniform_forward_anchors.growthBound L) := by
  let base := polyBaseRequest A evalMap p D R
  obtain ⟨I_C, hProfile, hsub, hB, hG, hU, hrate, hgrowth, history_C, hh⟩ :=
    D.uniform_forward_anchors.subspace_produce pd Mc base
      (T.ofRestrictionSmaller (polyOrdinaryCentralOperation A p).restriction
        (show ((polySrc A p D R).overlay (D.plan base).working).ordinary.smaller ⊆
          (D.plan base).working.ordinary.smaller from Set.Subset.rfl)) hT
  have hext := polyPrepared_growthExtension_base A evalMap p D R
  let history : ℕ → PolyHistory A evalMap p D := fun q =>
    { request := polySrc A p D R
      zeros := polySrc_zeros A p D R
      baseHistory := history_C q
      prep_refines := by
        rw [(hh q).1, polyDemandPrep_eq]
        exact (D.plan base).refines
      joins_eq := by
        rw [(hh q).1]
        exact (D.availability.initial_joins base).trans
          ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).controlsLoose
            (polySrc A p D R)).retainedJoins
      growth := by
        rw [polyDemandPrep_eq]
        exact PacketLabelGrowth.raiseSideWeight ((hh q).2.2.2 _ hext) }
  exact ⟨I_C, history, hProfile, hsub, hB, hG, hU, hrate, hgrowth, fun q => ⟨rfl, (hh q).1, (hh q).2.1,
    (hh q).2.2.1, (hh q).2.2.2⟩⟩

end History

/-- The selected differentiated estimates cover every required occurrence
of an overlay at a single family threshold. The points and lifts stay fixed.
Source: 03-separation.tex:91–147,1335–1354 and 04-calculus.tex:46–77,245–313. -/
def overlayAnchorsOfBounds {P : PacketCore Tag F n b} {S O : PacketRequest m n k b}
    {targets : PacketTargets P (S.overlay O)} {expressions : List (RateExpression m)}
    (op : PacketRestriction C P) (M : LooseEvaluationMap C P) (hMO : (M.prepare S).Refines O)
    (I : IndependentAnchorTests
      (targets.ofRestrictionSmaller op
        (show (S.overlay O).ordinary.smaller ⊆ O.ordinary.smaller from Set.Subset.rfl))
      expressions)
    (B : DifferentiatedPacketBounds
      (I.family.weaken (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl)
      (fun q => M.evaluateOverlay hMO (I.evaluation q))) :
    IndependentAnchorTests targets expressions :=
  I.ofEvaluation (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl rfl rfl rfl
    (fun q => M.evaluateOverlay hMO (I.evaluation q))
    (fun q sign => congrFun (congrFun (M.evaluateOverlay_lift hMO (I.evaluation q)) sign) _)
    (PacketFamilyCoverage.of_bounds B.toUniformPacketBounds)

/-- Path availability for the polynomial plan.
Source: 04-calculus.tex:245–313,300–310. -/
def polyOrdinaryAvailability (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    PacketAvailability (polyOrdinaryTerminalCore A p) (polyPreparedPlan A evalMap p D) where
  History := PolyHistory A evalMap p D
  state := PolyHistory.state
  free_rules h := D.availability.free_rules h.baseHistory
  next := polyHistoryNext reads
  requested h R' hr words := PacketRequest.overlay_refines_left (polyDemand_refines R')
    (((polyOrdinaryFullMap (polySourceTuple A evalMap) p).refines _).trans
      (polyHistoryNext reads h R' hr words).prep_refines)
  compatible h R' hr words := LaterRequestExtension.overlay_step hr
    (D.availability.compatible h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words))
    (polyDemand_refines R') (fun _ ht _ => ht)
  initial_joins R := (D.availability.initial_joins _).trans
    (polyPrepared_controlsLoose A evalMap p D R).retainedJoins
  extension_joins h R' hr words := (polyHistoryNext reads h R' hr words).joins_eq
  clock_expression h :=
    h.family.logarithm_comparisons ⟨m - 1, by have hpos := C.firstBand.isLt; omega⟩
  gap_expressions h j l hjl := h.family.gap_comparisons j l hjl
  same_path h R' hr words :=
    D.availability.same_path h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words)
  anchor h R' hr words := D.availability.anchor h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words)
  lifts h R' hr words := by
    let next := polyHistoryNext reads h R' hr words
    exact (next.M.evaluateOverlay_lift next.prep_refines
      ((D.availability.state next.baseHistory).evaluation ())).trans
      ((D.availability.lifts h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words)).trans
        (h.M.evaluateOverlay_lift h.prep_refines
          ((D.availability.state h.baseHistory).evaluation ())).symm)
  joins h R' hr words sign j hj := by
    rw [PolyHistory.room, PolyHistory.room]
    exact D.availability.joins h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words) sign j hj
  join_collars h R' hr words sign j hj := by
    rw [PolyHistory.room, PolyHistory.room]
    exact D.availability.join_collars h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words) sign j hj
  collar_window h R' hr words :=
    (((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).controlsLoose
      R').collarWindowConstant).symm.le.trans
      (D.availability.collar_window h.baseHistory _ (polyNextRequest_laterExtension h R' hr)
      (polyNextPreparedDemands reads h R' words))
  through_anchors R T := by
    let M := polyOrdinaryFullMap (polySourceTuple A evalMap) p
    let P := (polyOrdinaryCentralOperation A p).restriction
    let base := polyBaseRequest A evalMap p D R
    let Q := (D.plan base).working
    obtain ⟨I_C, history, -, -, ⟨B_C⟩, -, -, -, hgrowth_C, hh⟩ := polyProducedHistories (A := A)
      (evalMap := evalMap) (p := p) (D := D) R T 0 Fin.elim0 (fun _ e => e.elim0)
    have hPO' : (M.prepare (polyRaised A evalMap p D R)).Refines Q := by
      rw [polyRaisedPrep_eq]
      exact (D.plan base).refines
    have hG : PacketLabelGrowth I_C.family I_C.evaluation (M.prepare (polyRaised A evalMap p D R))
        (D.uniform_forward_anchors.growthBound (polyPrep A evalMap p D R)) := by
      rw [polyRaisedPrep_eq]
      exact PacketLabelGrowth.raiseSideWeight
        (hgrowth_C _ (polyPrepared_growthExtension_base A evalMap p D R))
    let covered := (M.boundsOfBase ℕ _ Q hPO' I_C.family I_C.evaluation _ B_C hG
      (PolyHistory.side (history 0) |> fun h => by
        rw [(hh 0).1] at h
        exact h)).choose
    refine ⟨overlayAnchorsOfBounds (S := polyRaised A evalMap p D R) P M hPO' I_C covered,
      history, fun q => ⟨?_, ?_, ?_⟩⟩
    · change (polyDemand A evalMap p D (history q).request).overlay
        (D.availability.state (history q).baseHistory).request = (polySrc A p D R).overlay Q
      rw [(hh q).1, (hh q).2.1]
      rfl
    · exact PacketTest.weaken_heq (hh q).2.1
        (by
          change (polyDemand A evalMap p D (history q).request).overlay
            (D.availability.state (history q).baseHistory).request = (polySrc A p D R).overlay Q
          rw [(hh q).1, (hh q).2.1]
          rfl)
        (hh q).2.2.1
        (PacketRequest.overlay_refines_right ((M.refines _).trans (history q).prep_refines))
        (PacketRequest.overlay_refines_right ((M.refines _).trans hPO'))
    · change (M.evaluateOverlay (history q).prep_refines
          ((D.availability.state (history q).baseHistory).evaluation ())).lift =
        (M.evaluateOverlay hPO' (I_C.evaluation q)).lift
      exact (M.evaluateOverlay_lift (history q).prep_refines _).trans
        ((hh q).2.2.2.1.trans (M.evaluateOverlay_lift hPO' _).symm)

/-- Independent anchor tests for `polyOrdinaryTerminalCore A p`, from the
base independent tests at the raised base request.
Source: 04-calculus.tex:245–313,704–794. -/
theorem polyOrdinaryIndependentTests (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) (R : PacketRequest m n k b)
    (targets : PacketTargets (polyOrdinaryTerminalCore A p)
      (polyPreparedPlan A evalMap p D R).working) :
    Nonempty (IndependentAnchorTests targets (polyPreparedPlan A evalMap p D R).comparisons) := by
  obtain ⟨I, _⟩ := (polyOrdinaryAvailability A evalMap p D reads).through_anchors R targets
  exact ⟨I⟩

end Hilbert16.PacketCalculus
