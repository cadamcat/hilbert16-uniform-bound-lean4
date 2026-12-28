import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.SeededPayloadGrowthContinuation
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadAnchorLaws
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadFromSeededFamily
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadControlPlanFit
import Hilbert16.FramePolynomial.Plan
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.Histories
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Complete histories on a supplied framed polynomial family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers.PathSupply
  Hilbert16.InversePackets.DatumEstimates Hilbert16.LocalElimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable (D : PacketData C)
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

local notation "src" => (fun R => frameContextSourceRequest C
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "joint" => framePolyCanonicalCutJoint A p (fun e => L.growthBound (index e))
  (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
local notation "base" => framePolyPayloadContextRequest A p Z prepare src
local notation "Payload" => framePolyCutPayloadData D hstates Src prepare refines W L prepareWords A index hindex p Z fit

set_option maxHeartbeats 3000000 in
/-- Register the actual tests of the framed polynomial lift at the fixed
output plan. New histories on these tests use their seeded context states,
while the datum's original anchor histories remain available.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,245–313. -/
theorem framePolyPayload_growthHistories_of_seededFamily
    (G : PacketPathState C → Prop)
    (continues : ContinuationClosed C G)
    (planned : ∀ context, G context → ∃ Q : PacketRequest m n k b,
      context.request = (D.plan Q).working)
    (seeds : ∀ context, G context → ∀ x : β,
      ∃ E : ∀ i, PacketEvaluation (Src x).core (context.family.test i),
        (∀ i, (Src x).Good context.request (context.family.test i) (E i)) ∧
        ∀ i, (E i).lift = (context.evaluation i).lift)
    (R : PacketRequest m n k b) {κ : Type}
    (family : ControlledPacketTests F b (D.plan (base R)).working κ)
    (evaluation : ∀ i, PacketEvaluation C (family.test i))
    (state : κ → PacketPathState C) (stateGood : ∀ i, G (state i))
    (stateRequest : ∀ i, (state i).request = (D.plan (base R)).working)
    (stateTest : ∀ i, HEq ((state i).family.test ()) (family.test i))
    (stateLifts : ∀ i, ((state i).evaluation ()).lift = (evaluation i).lift) :
    let K := (framePolyPayloadControlPlan A p Z R).working
    let out := family.weaken (PacketRequest.frameOverlay_refines_right
      (framePolyPayloadControl_refines_context D A p Z prepare src refines joint.2.1 R)) rfl
    ∃ (V : PacketPathSupply (framePolyPayloadCore A p Z) Payload) (history : κ → V.History),
      AvailabilityLabelGrowth V (Payload).uniform_forward_anchors.growthBound ∧
      ∀ i, (V.state (history i)).request = ((Payload).plan R).working ∧
        HEq ((V.state (history i)).family.test ()) (out.test i) ∧
        ((V.state (history i)).evaluation ()).lift = (evaluation i).lift := by
  classical
  intro K out
  let stateGrowth (S : PacketPathState (framePolyPayloadCore A p Z)) :=
    ∀ J, J.Refines S.request →
      PacketLabelGrowth S.family S.evaluation J ((Payload).uniform_forward_anchors.growthBound J)
  let selected (S : PacketPathState (framePolyPayloadCore A p Z)) : Prop :=
    (∃ R' : PacketRequest m n k b, ∃ context, G context ∧
      (prepare (src R')).Refines context.request ∧ FramePayloadStateOn S R' context) ∧ stateGrowth S
  have closed : ContinuationClosedAtJoins selected := by
    intro old origin Rnext next _
    obtain ⟨⟨S, context, good, paid, displays⟩, _⟩ := origin
    obtain ⟨outState, ⟨context', good', paid', displays'⟩,
        ⟨step, collars, window⟩, growth⟩ :=
      framePolyPayload_continue_seededGrowth D Src prepare refines W L A index hindex p Z
        G continues planned seeds displays good paid Rnext next
    exact ⟨outState, ⟨⟨_, context', good', paid', displays'⟩, growth⟩,
      step, fun sign j hj _ => collars sign j hj, window⟩
  obtain ⟨V, register, state_eq, origin⟩ := initialChart_addClosedStatesAtJoins Payload selected closed
  have growth : AvailabilityLabelGrowth V (Payload).uniform_forward_anchors.growthBound := by
    intro h J demand
    rcases origin h with ⟨old, native⟩ | extra
    · revert demand
      rw [native]
      exact framePolyCutPayload_labelGrowth D hstates Src prepare refines W L prepareWords A index hindex p Z fit old J
    · exact extra.2 J demand
  let O := (D.plan (base R)).working
  have plan_eq : ((Payload).plan R).working = K.frameOverlay O := rfl
  have paid : (prepare (src K)).Refines O :=
    (framePolyBase_refines prepare (src K) R).trans (D.plan (base R)).refines
  have member (i : κ) : ∃ h : V.History,
      (V.state h).request = ((Payload).plan R).working ∧
      HEq ((V.state h).family.test ()) (out.test i) ∧
      ((V.state h).evaluation ()).lift = (evaluation i).lift := by
    obtain ⟨hR, eval, ⟨bounds⟩, lifts, memberGrowth⟩ :=
      framePolyPayload_of_seededFamily D Src prepare refines W L A index hindex p Z
        K (state i).request ((stateRequest i).symm ▸ paid)
        (planned (state i) (stateGood i)) (state i).family (state i).evaluation
        (seeds (state i) (stateGood i))
    let outState : PacketPathState (framePolyPayloadCore A p Z) :=
      ⟨K.frameOverlay (state i).request, (state i).family.weaken
        (PacketRequest.frameOverlay_refines_right hR) rfl, eval, bounds⟩
    have eligible : selected outState :=
      ⟨⟨K, state i, stateGood i, (stateRequest i).symm ▸ paid, hR, rfl, HEq.rfl, lifts ()⟩, memberGrowth⟩
    let h := register outState eligible
    have exactState := state_eq outState eligible
    have here : K.frameOverlay (state i).request = K.frameOverlay O :=
      congrArg (fun Q : PacketRequest m n k b => K.frameOverlay Q) (stateRequest i)
    have test_eq : HEq (outState.family.test ()) (out.test i) :=
      PacketTest.weaken_heq (stateRequest i) here (stateTest i)
        (PacketRequest.frameOverlay_refines_right hR)
        (PacketRequest.frameOverlay_refines_right
          (framePolyPayloadControl_refines_context D A p Z prepare src refines joint.2.1 R))
    have state_eq : (V.state h).request = outState.request :=
      congrArg (fun S : PacketPathState (framePolyPayloadCore A p Z) => S.request) exactState
    have test_agrees : HEq ((V.state h).family.test ()) (outState.family.test ()) := by
      rw [exactState]
    have lift_agrees : ((V.state h).evaluation ()).lift = (outState.evaluation ()).lift := by
      rw [exactState]
    exact ⟨h, state_eq.trans (here.trans plan_eq.symm), test_agrees.trans test_eq,
      lift_agrees.trans ((lifts ()).trans (stateLifts i))⟩
  choose history spec using member
  exact ⟨V, history, growth, spec⟩

#print axioms framePolyPayload_growthHistories_of_seededFamily

end Hilbert16.FramePolynomial
