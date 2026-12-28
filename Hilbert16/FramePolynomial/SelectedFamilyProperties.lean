import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.CanonicalProductRule
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.SelectedFrameOverlayProperties
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedAvailability
import Hilbert16.FramePolynomial.SelectedFamilyImage
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Certificates and profiles of selected polynomial images

Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:34–77,704–790.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The polynomial image of a given selected context family has the transported
certificate whenever the context family is certified. Its growth at the
original input and its ordinary properties use the same actual family, with
the same scalar profiles and centers. The preparation and joins are required
at this context request.
Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:34–77,704–790.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolySelectedFamilyImage_properties {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (K O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    (hPO : (prepare (Q (framePolyControlPlan A p D K).working)).Refines O)
    (hjoins : O.retainedJoins = K.retainedJoins) :
    let I := framePolySelectedFamilyImage D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule K O S hPO hjoins
    let S' := I.val
    let R := (framePolyControlPlan A p D K).working.frameOverlay O
    (D.uniform_forward_anchors.certified O S →
      D.uniform_forward_anchors.TransportCertificate
        (fun H : FramePolySelectedHistory D A p prepare Q g => H.source.context)
        D.uniform_forward_anchors.rateConstant g R S') ∧
    S'.GrowthAt K g ∧
    (S.StartFloor → S'.StartFloor) ∧
    (S.SlowStrips → S'.SlowStrips) ∧
    (UniformHorizontalPhase S.family → UniformHorizontalPhase S'.family) ∧
    ∀ (x : ℕ → Space n) (center : ℕ → ℝ),
      (S.ValueOffsetProfile x center → S'.ValueOffsetProfile x center) ∧
      (S.SlowValueOffsetProfile x center → S'.SlowValueOffsetProfile x center) := by
  let I := framePolySelectedFamilyImage D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule K O S hPO hjoins
  obtain ⟨hRO, hfamily⟩ := I.property.1
  have properties := frameSelectedFrameOverlay_properties D.uniform_forward_anchors
    (fun H : FramePolySelectedHistory D A p prepare Q g => H.source.context)
    g hRO S I.val hfamily I.property.2.2.1 I.property.2.2.2.2.2
  exact ⟨properties.1,
    properties.2.1 K (frameOverlay_refines_of (framePolyControlPlan A p D K).refines hRO),
    properties.2.2⟩

end Hilbert16.FramePolynomial
