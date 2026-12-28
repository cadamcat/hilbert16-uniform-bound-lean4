import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardAnchorCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.ItemGuardFamily
import Hilbert16.FramePolynomial.PayloadAnchorCopy
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadAvailability.Transport
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Responses
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAimedFamilies
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Certified aimed families with retained polynomial payloads

Source: 03-separation.tex:78–112,1131–1166,1288–1299;
04-calculus.tex:34–77,95–127,704–794.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Filter
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The payload copy of a finite state is its copy to the two layers of item domains. -/
private theorem payloadPathState_eq {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b) (P : PacketPathState (framePolyCore A p)) :
    PayloadAvailability.pathState A p Z P
        (PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z P.bounds) =
      ItemGuard.pathState (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
        (ItemGuard.pathState (framePolyCore A p) (framePolyInitialSourceDomains A p) P) := rfl

/-- Copy one whole controlled family and its common differentiated bound to
its payload core, keeping every original history and test.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def framePolyPayloadFamilyOfRequest {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    {c : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily
      (framePolyRequestAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule) c R) :
    SelectedHistoryFamily
      (framePolyPayloadRequestAvailability D hstates Src prepare refines W L
        A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule) c R :=
  ItemGuard.familyTwice (framePolyCore A p) (framePolyInitialSourceDomains A p) (framePolyPayloadLists A p Z)
    (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) S

/-- The same context histories retain the original source certificate and
the family and member-state growth at every requested extension.
Source: 03-separation.tex:91–112; 04-calculus.tex:288–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyPayloadFamilyOfRequest_properties {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    {c : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily
      (framePolyRequestAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule) c R) :
    let S' := framePolyPayloadFamilyOfRequest D hstates Src prepare refines W L
      A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule S
    (∀ q, S'.history q = S.history q) ∧
    (D.uniform_forward_anchors.TransportCertificate
      (fun H : FramePolyRequestHistory D A p prepare Q g => H.context) c g R S →
      D.uniform_forward_anchors.TransportCertificate
        (fun H : FramePolyRequestHistory D A p prepare Q g => H.context) c g R S') ∧
    ∀ K : PacketRequest m n k b, S.GrowthAt K g → S'.GrowthAt K g := by
  intro S'
  exact ⟨fun _ => rfl,
    fun hcert => ItemGuard.familyTwice_certificate (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds)
      D.uniform_forward_anchors (fun H : FramePolyRequestHistory D A p prepare Q g => H.context) S hcert,
    fun _ hK => ItemGuard.familyTwice_growthAt (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds)
      S hK⟩

/-- The payload family is the literal copy of the whole request family: the same tests and
histories, the copied evaluations and common bound, and exact members when the original
members are exact. Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:34–77,95–127. -/
theorem framePolyPayloadFamilyOfRequest_copy {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    {c : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily
      (framePolyRequestAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule) c R) :
    let S' := framePolyPayloadFamilyOfRequest D hstates Src prepare refines W L
      A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule S
    HEq S'.family S.family ∧
      HEq S'.evaluation (fun q => framePolyPayloadEvaluation A p Z
        (framePolyGuardedEvaluation A p (S.evaluation q))) ∧
      HEq S'.bounds (PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) ∧
      (∀ q, S'.history q = S.history q) ∧ (S.Exact → S'.Exact) ∧
      ∀ h : PacketRequest m n k b → ℝ, S.LabelGrowth h → S'.LabelGrowth h := by
  let copied := fun S : PacketPathState (framePolyCore A p) =>
    PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds
  exact ⟨heq_of_eq (ItemGuard.familyTwice_family (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) copied S),
    ItemGuard.familyTwice_evaluation (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) copied S,
    ItemGuard.familyTwice_bounds (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) copied S,
    fun _ => rfl,
    ItemGuard.familyTwice_exact (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) copied S,
    fun _ => ItemGuard.familyTwice_labelGrowth (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) copied S⟩

/-- When every original member state is the restriction of its common family, every payload
state is the restriction of the copied family with its copied common bound.
Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:34–77,95–127. -/
theorem framePolyPayloadFamilyOfRequest_state {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    {c : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily
      (framePolyRequestAvailability D hstates Src prepare refines W L
        A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule) c R)
    (q : ℕ)
    (hq : (S.history q).state = {
      request := R
      family := S.family.reindex (fun _ : Unit => q)
      evaluation := fun _ => S.evaluation q
      bounds := S.bounds.reindex (fun _ : Unit => q) }) :
    let S' := framePolyPayloadFamilyOfRequest D hstates Src prepare refines W L
      A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule S
    PayloadAvailability.pathState A p Z (S.history q).state
        (PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z (S.history q).state.bounds) = {
      request := R
      family := S'.family.reindex (fun _ : Unit => q)
      evaluation := fun _ => S'.evaluation q
      bounds := S'.bounds.reindex (fun _ : Unit => q) } := by
  have copied := ItemGuard.familyTwice_pathState (framePolyCore A p) (framePolyInitialSourceDomains A p)
    (framePolyPayloadLists A p Z)
    (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) S q hq
  exact (payloadPathState_eq A p Z (S.history q).state).trans copied

/-- The original aimed producer supplies full certified aimed families on the
same payload availability used for initial anchors. Its targets, scalar
profile, source certificate and request-level growth are retained.
Source: 03-separation.tex:78–112,1131–1166,1288–1299;
04-calculus.tex:34–77,95–127,704–794.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyPayloadRequestAimed {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    let V := framePolyPayloadRequestAvailability D hstates Src prepare refines W L
      A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
    ∀ (d : ℕ) (M : Fin d → Fin n → ℝ) (K : PacketRequest m n k b)
      (T : PacketTargets (framePolyPayloadCore A p Z)
        (framePolyPlan A p D prepare refines Q hQ K).working),
      (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
      ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ)
        (S : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant
          (framePolyPlan A p D prepare refines Q hQ K).working),
        StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
        (∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (T.point (σ q) j : ℂ)) ∧
        (∀ q, (S.evaluation q).lift true (framePolyPayloadCore A p Z).firstBand = T.lift (σ q)) ∧
        S.SlowStrips ∧ (∀ q z, OrdinaryConstraint b M ((S.family.test q).ordinary.value z)) ∧
        D.uniform_forward_anchors.TransportCertificate
          (fun H : FramePolyRequestHistory D A p prepare Q g => H.context)
          D.uniform_forward_anchors.rateConstant g
          (framePolyPlan A p D prepare refines Q hQ K).working S ∧
        S.GrowthAt K g ∧
        S.SlowValueOffsetProfile (fun q i => T.point (σ q) (Fin.castAdd k i))
          (fun q => (S.family.test q).workingAnchor + lead q) := by
  intro V d M K T hM
  let T₀ : PacketTargets (framePolyCore A p)
      (framePolyPlan A p D prepare refines Q hQ K).working :=
    framePolyPayloadSourceTargets A p Z T
  have hM₀ : ∀ q, OrdinaryConstraint b M (fun j => (T₀.point q (Fin.castAdd k j) : ℂ)) := by
    rw [show T₀.point = T.point from framePolyPayloadSourceTargets_point A p Z T]
    exact hM
  obtain ⟨σ, lead, S, hσ, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
      hconstraint, hcert, hgrowth, hprofile⟩ :=
    framePolyRequestAimed D hstates Src prepare refines W L A index hindex p
      Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule d M K T₀ hM₀
  have properties := framePolyPayloadFamilyOfRequest_properties D hstates Src prepare refines W L
    A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule S
  obtain ⟨input, lift, slow, profile⟩ := ItemGuard.familyTwice_aimed (framePolyCore A p)
    (framePolyInitialSourceDomains A p) (framePolyPayloadLists A p Z)
    (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) S T σ _ _
    ⟨hinput, hlift, hslow, hprofile⟩
  exact ⟨σ, lead, framePolyPayloadFamilyOfRequest D hstates Src prepare refines W L
    A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule S,
    hσ, hlead, hleadTendsto, hanchor, input, lift, slow,
    hconstraint, properties.2.1 hcert, properties.2.2 K hgrowth, profile⟩

end Hilbert16.FramePolynomial
