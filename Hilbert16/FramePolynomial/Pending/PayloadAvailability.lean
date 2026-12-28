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
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedAvailability
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.GuardedPlan
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadAvailability.Transport
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Responses
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Availability with retained histories on native polynomial payloads -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/- The original availability is constructed from the context and library.
Copy its evaluations and differentiated bounds to the payload core on the
identical tests and working requests. Keep its history and next map; the
projection is the identity. Domain guards change no primitive formula.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,95–158. -/
/-- Construct payload availability from the original context and library,
retaining the whole source histories, path families and copied evaluations.
The bijection also retains every later history choice. No availability or
bound on the payload core is an input.
Source: 03-separation.tex:78–112,1211–1287;
04-calculus.tex:46–77,95–158,245–313.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyPayloadAvailability_exists {C : PacketCore Tag F n b} (D : PacketData C)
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
    let V₀ := framePolyGuardedRequestAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
    ∃ V : PacketAvailability (framePolyPayloadCore A p Z)
        (framePolyPayloadPlan A p Z D prepare refines Q hQ),
      V.History = V₀.History ∧
      ∃ projection : V.History → V₀.History,
        Function.Bijective projection ∧
        (∀ h, (V.state h).request = (V₀.state (projection h)).request ∧
          HEq (V.state h).family (V₀.state (projection h)).family ∧
          HEq (V.state h).evaluation
            (fun u => framePolyPayloadEvaluation A p Z ((V₀.state (projection h)).evaluation u))) ∧
        ∀ h (R' : PacketRequest m n k b)
          (hr : LaterRequestExtension (V.state h).request R')
          (hr₀ : LaterRequestExtension (V₀.state (projection h)).request R')
          (held : HeldDemandsKept (V.state h).request R')
          (held₀ : HeldDemandsKept (V₀.state (projection h)).request R'),
          projection (V.next h R' hr held) = V₀.next (projection h) R' hr₀ held₀ := by
  let V := framePolyRequestAvailability D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hSelected hrule
  let bounds := fun S : PacketPathState (framePolyCore A p) =>
    PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds
  refine ⟨PayloadAvailability.ofSource A p Z D prepare refines Q hQ V bounds, ?_⟩
  exact PayloadAvailability.retainsSource A p Z D prepare refines Q hQ V bounds

end Hilbert16.FramePolynomial
