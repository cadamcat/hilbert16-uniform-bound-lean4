import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IdentityBoundsTransport
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailAtlas
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Bounds
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Carrier
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Projection
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Requests
import Hilbert16.OwningSymbols.Tails
/-! # Selected histories carrying the operational tail's growth evidence -/

noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p 0 g)

structure History where
  input : PacketRequest m n k b
  base : D.availability.History
  refines : (raisedRequest T (finitePreparation (C := C) p T.atlas input)).Refines
    (D.availability.state base).request
  growth : PacketLabelGrowth (D.availability.state base).family (D.availability.state base).evaluation
    (demand T (finitePreparation (C := C) p T.atlas input))
    (growthConstant T (finitePreparation (C := C) p T.atlas input))

namespace History

variable {T}

/-- The finite preparation of the history's own request. -/
abbrev preparation (h : History T) : FinitePreparation (C := C) p T.atlas h.input :=
  finitePreparation p T.atlas h.input

theorem lower_refines (h : History T) :
    h.preparation.plan.working.Refines (D.availability.state h.base).request :=
  (plan_refines_raised T h.preparation).trans h.refines

def working (h : History T) : PacketRequest m n k b :=
  h.preparation.plan.working.overlay (D.availability.state h.base).request

theorem working_refines (h : History T) :
    h.working.Refines (D.availability.state h.base).request :=
  PacketRequest.overlay_refines_right h.lower_refines

def family (h : History T) : ControlledPacketTests F b h.working Unit :=
  (D.availability.state h.base).family.weaken h.working_refines rfl

def evaluation (h : History T) : ∀ u, PacketEvaluation C (h.family.test u) :=
  fun u => ((D.availability.state h.base).evaluation u).weaken h.working_refines

/-- The selected evaluation keeps its threshold when the demand is
restricted. Its numerical controls come directly from the base family.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–158. -/
def state (h : History T) : PacketPathState C :=
  let X := D.availability.state h.base
  let growth := PacketLabelGrowth.of_uniformBounds X.bounds.toUniformPacketBounds h.lower_refines
  let bounds := PreparedBoundsTransport.identity C Unit h.preparation.plan.working X.request
    h.lower_refines X.family X.evaluation X.bounds.constant X.bounds growth
    h.preparation.plan.working.minimumSideWeight_positive.le
  ⟨h.working, h.family, h.evaluation, bounds.choose⟩

open Hilbert16.IndependentDerivatives

/-- Give the tail exactly the backward allowance retained by the base history.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77. -/
def aligned (h : History T) : PacketRequest m n k b :=
  (raisedTailRequest T h.preparation).withBackstep (D.availability.state h.base).request.backstep
    (RequestBoundsRestriction.refines_backstep (S := h.preparation.plan.working) h.lower_refines)

/-- At the new left endpoint the base still carries every finite demand.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,356–402. -/
theorem aligned_refines (h : History T) (stable : TailBackstepStable T) :
    (T.demand h.aligned (laterPart_prefix p h.preparation.plan.working)).Refines
      (D.availability.state h.base).request :=
  tail_demand_withBackstep stable (R := raisedTailRequest T h.preparation)
    (laterPart_prefix p h.preparation.plan.working)
    ((raised_demand_refines T h.preparation).trans h.refines)
    (RequestBoundsRestriction.refines_backstep (S := h.preparation.plan.working) h.lower_refines)

/-- Evaluate the unchanged finite tail on the interval of the chosen base.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:356–402. -/
def rawTail (h : History T) (stable : TailBackstepStable T) (u : Unit) :
    TailEvalOn (tailRequested p 0 h.aligned)
      T.atlas ((D.availability.state h.base).evaluation u) :=
  T.evaluate h.aligned (laterPart_prefix p h.preparation.plan.working)
    (D.availability.state h.base).request (h.aligned_refines stable)
    ((D.availability.state h.base).family.test u) ((D.availability.state h.base).evaluation u)

theorem labels_requested (h : History T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (htail : IsLaterTailLabel p.castSucc ⟨j.castSucc, α⟩)
    (ha : (sign, ⟨j.castSucc, α⟩) ∈ h.working.labels) :
    (sign, ⟨j.castSucc, α⟩) ∈
      (tailRequested p 0 h.aligned).labels := by
  have haPlan : (sign, ⟨j.castSucc, α⟩) ∈ h.preparation.plan.working.labels := by
    simpa [working, PacketRequest.overlay] using ha
  exact Finset.mem_union_left _ (laterLabels_mem haPlan htail)

theorem transitions_requested (h : History T) (t : TransitionRequest m)
    (ht : t ∈ h.working.transitions)
    (htail : IsLaterTailLabel p.castSucc ⟨t.band.castSucc, t.prefixValues⟩) :
    t ∈ (tailRequested p 0 h.aligned).transitions := by
  have htPlan : t ∈ h.preparation.plan.working.transitions := by
    simpa [working, PacketRequest.overlay] using ht
  exact laterTransitions_mem htPlan htail

theorem uses_requested (h : History T) (u : PacketDomainUse m) (hu : u ∈ h.working.domainUses)
    (hn : u.backgroundNode = none)
    (hv : u.owner.val = u.label.1.val ∨
      (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m)
    (later : IsLaterTailLabel p.castSucc u.label) :
    u ∈ (tailRequested p 0 h.aligned).domainUses := by
  exact mem_tailRequest_main T h.preparation u hu hn hv later

/-- Retain the active occurrences of this later tail with the original input.
Source: 03-separation.tex:132–147 and 04-calculus.tex:95–109,356–402. -/
def tail (h : History T) (stable : TailBackstepStable T) (u : Unit) :
    LaterTailEvaluation (operationalLaterTailAtlas T) (h.state.evaluation u) :=
  laterEvaluation (T := T) h.working_refines (h.rawTail stable u) le_rfl
    h.labels_requested h.uses_requested

/-- The extension changes no growth occurrence of the prepared request.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,288–304. -/
theorem raised_growth (h : History T) : PacketLabelGrowth
    (D.availability.state h.base).family (D.availability.state h.base).evaluation
    (T.demand h.aligned (laterPart_prefix p h.preparation.plan.working))
    (growthConstant T h.preparation) := by
  apply PacketLabelGrowth.of_sameShape
    (T.demand_sameShape h.aligned (raisedTailRequest T h.preparation)
      (laterPart_prefix p h.preparation.plan.working)
      (laterPart_prefix p h.preparation.plan.working) ⟨rfl, rfl, rfl, rfl⟩)
  rw [raised_tail_demand]
  exact PacketLabelGrowth.of_sameShape (L' := demand T h.preparation) ⟨rfl, rfl, rfl, rfl⟩ h.growth

/-- On the histories used here choose the canonical truncations and the
support on the exposed evaluation together. Only the summands of the
exposed occurrences must use that support. Source: 03-separation.tex:91–147,
174–205,1380–1392 and 04-calculus.tex:46–77,101–127,356–402,407–429. -/
def SupportedChoices (stable : TailBackstepStable T) : Prop :=
  ∀ h : History T, TailUsesGuarded h.aligned →
    PacketLabelGrowth (D.availability.state h.base).family
      (D.availability.state h.base).evaluation
      (T.demand h.aligned (laterPart_prefix p h.preparation.plan.working))
      (growthConstant T h.preparation) →
    T.sideNeed h.aligned (growthConstant T h.preparation) ≤ h.aligned.minimumSideWeight →
    ∃ TB : Hilbert16.OwningSymbols.TailBoundsOn (tailRequested p 0 h.aligned) T.atlas
        (D.availability.state h.base).family (D.availability.state h.base).evaluation
        (D.availability.state h.base).bounds (h.rawTail stable),
      (∀ t ht, (TB.transition t ht).truncation =
        sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues t.budget) ∧
      ExposedSupport (T := T) (Q := h.working) h.labels_requested h.uses_requested
        (fun _ hw => hw) TB

/-- Project the estimates of the selected jointly supported decomposition.
Source: 03-separation.tex:149–205 and 04-calculus.tex:356–402,407–429. -/
theorem bounds (stable : TailBackstepStable T) (hsrc : SupportedChoices stable) (h : History T) :
    Nonempty (UniformLaterTailBounds (operationalLaterTailAtlas T) h.state.family
      h.state.evaluation (h.tail stable)) := by
  have side : T.sideNeed h.aligned (growthConstant T h.preparation) ≤
      h.aligned.minimumSideWeight := by
    have hj := stable.side (raisedTailRequest T h.preparation)
      (D.availability.state h.base).request.backstep
      (RequestBoundsRestriction.refines_backstep (S := h.preparation.plan.working) h.lower_refines)
      (growthConstant T h.preparation)
    exact hj.le.trans (side_paid T h.preparation)
  obtain ⟨TB, _, support⟩ := hsrc h
    (tailRequest_guarded T h.preparation) h.raised_growth side
  exact completeBounds (T := T) (S := tailRequested p 0 h.aligned) h.working_refines rfl rfl rfl rfl le_rfl
    h.labels_requested
    h.uses_requested (fun _ hw => hw) h.transitions_requested
    (D.availability.state h.base).bounds (h.rawTail stable) TB support

end History

end Hilbert16.InversePackets.OperationalLaterTailData

#print axioms Hilbert16.InversePackets.OperationalLaterTailData.History.bounds
