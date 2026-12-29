import Hilbert16.FramePolynomial.PayloadGrowth
/-! # Availability on retained polynomial payload requests

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,288–313.
-/

noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The payload availability on the original polynomial request histories,
with each whole differentiated state bound copied internally.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def framePolyPayloadRequestAvailability {C : PacketCore Tag F n b} (D : PacketData C)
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
    PacketAvailability (framePolyPayloadCore A p Z)
      (framePolyPayloadPlan A p Z D prepare refines Q hQ) :=
  PayloadAvailability.ofSource A p Z D prepare refines Q hQ
    (framePolyRequestAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule)
    (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds)

/-- Every stored payload state has the original request growth constant.
Source: 03-separation.tex:91–112; 04-calculus.tex:288–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyPayloadRequestAvailability_growth {C : PacketCore Tag F n b} (D : PacketData C)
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
    AvailabilityLabelGrowth
      (framePolyPayloadRequestAvailability D hstates Src prepare refines W L
        A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule) g := by
  exact ItemGuard.availabilityTwice_growth (framePolyCore A p) (framePolyInitialSourceDomains A p)
    (framePolyPayloadLists A p Z)
    (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds)
    (framePolyRequestAvailability_growth D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule)

/-- A payload state has the request, test and lift of the polynomial state it copies.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem framePolyPayloadRequestAvailability_member {C : PacketCore Tag F n b} (D : PacketData C)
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
    (h : FramePolyRequestHistory D A p prepare Q g)
    {R : PacketRequest m n k b} {T T₀ : PacketTest F n b R} (E : PacketEvaluation (framePolyCore A p) T₀)
    (hq : h.state.request = R ∧ HEq (h.state.family.test ()) T ∧ (h.state.evaluation ()).lift = E.lift) :
    let V := framePolyPayloadRequestAvailability D hstates Src prepare refines W L
      A index hindex p Z Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
    (V.state h).request = R ∧ HEq ((V.state h).family.test ()) T ∧
      ((V.state h).evaluation ()).lift = E.lift := by
  intro V
  obtain ⟨request, test, lift⟩ := ItemGuard.availabilityTwice_member (framePolyCore A p)
    (framePolyInitialSourceDomains A p) (framePolyPayloadLists A p Z)
    (framePolyRequestAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule)
    (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) h E hq
  exact ⟨request, test, lift.trans (framePolyPayloadEvaluation_lift A p Z E)⟩

end Hilbert16.FramePolynomial
