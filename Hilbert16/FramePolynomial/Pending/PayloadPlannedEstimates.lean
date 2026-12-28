import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.GuardedPlan
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Planned responses on polynomial cores with native payload guards -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Read original flags at the identical working request, then copy the
response to the existing payload core. Preserve the exact sources,
representatives, formula regularity, numerical losses and growth.
Both finite truncations must be those of the payload plan. Fixed
payload domains add guards without changing formulas or estimates. -/
/-- Planned responses for the existing payload polynomial core retain the
original library, two plan truncations and request-dependent growth.
Only the original controlled-family room predicate is required.
Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:46–77,95–127,245–313,407–452. -/
theorem framePolyPayloadPlannedEstimates_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (hseeds : FramePlannedSeeds D Src)
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    ∃ resp : ∀ (R : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b (framePolyPayloadPlan A p Z D prepare refines Q hQ R).working ι'),
        A'.Covers (framePolyPayloadPlan A p Z D prepare refines Q hQ R).comparisons →
        framePolyFamilyRooms D prepare refines A p Q hQ R ι' A' →
        ∀ E : ∀ i, PacketFlagEvaluation (framePolyPayloadCore A p Z) (A'.test i),
          FlagPacketResponse A' E,
      (∀ R ι' A' h hr E t ht, ((resp R ι' A' h hr E).bounds.transition t ht).truncation =
        (framePolyPayloadPlan A p Z D prepare refines Q hQ R).truncation t ht) ∧
      (∀ R ι' A' h hr E l sign j t ht matchAt,
        ((resp R ι' A' h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
          (framePolyPayloadPlan A p Z D prepare refines Q hQ R).backgroundTruncation l sign j t ht matchAt) ∧
      (∀ R ι' A' h hr E (L' : PacketRequest m n k b), L'.GrowthExtension R →
        PacketLabelGrowth (resp R ι' A' h hr E).family (resp R ι' A' h hr E).evaluation L' (g L')) := by
  exact ItemGuard.plannedResponses (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
    (framePolyGuardedPlan A p D prepare refines Q hQ) (framePolyFamilyRooms D prepare refines A p Q hQ) g
    (ItemGuard.plannedResponses (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPlan A p D prepare refines Q hQ) (framePolyFamilyRooms D prepare refines A p Q hQ) g
      (framePolyPlannedEstimates_exists D Src prepare refines hseeds W L A index hindex p Q g hQ hrule))

end Hilbert16.FramePolynomial
