import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinLoose
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Properties
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.Retest.FormalArray
/-! # Room-restored later requests -/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b}

/-- Restore the ordinary room while retaining the fixed transitions.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem later_join_loose {W Y R' S' : PacketRequest m n k b} (O : OrdinaryRoom n b)
    (hWY : W.NumericalControlsSame Y) (hSR : RequestControlsLoose S' R')
    (hr : LaterRequestExtension W R')
    (hsmall : O.smaller ⊆ Y.ordinary.smaller)
    (hlarge : O.larger ⊆ Y.ordinary.larger) (kept : Y.KeepsJoinedTransitions S') :
    LaterRequestExtension Y (joinWithRoomFull Y S' R' O) := by
  have hjoin := LaterRequestExtension.of_controlsLoose hWY hSR hr kept
  rcases hjoin with ⟨hRef, hmax, hbuf, hsafe, hcol, hnorm⟩
  rcases hRef with ⟨hlabels, hjoins, hderivs, hdomain, hweight, hepsilon, htransitions,
    hnormalizations, hjet, htaylor, hbackstep, _, _, hreq⟩
  refine ⟨⟨hlabels, hjoins, hderivs, hdomain, hweight, hepsilon, htransitions,
    hnormalizations, hjet, htaylor, hbackstep, hsmall, hlarge, ?_⟩,
    hmax, hbuf, hsafe, hcol, hnorm⟩
  intro U hU
  exact List.mem_append_left _ (hreq U hU)

theorem refines_withRoom {K Y : PacketRequest m n k b} (h : K.Refines Y)
    (O : OrdinaryRoom n b) (hs : O.smaller ⊆ Y.ordinary.smaller)
    (hl : O.larger ⊆ Y.ordinary.larger) : K.Refines (Y.withRoom O) := by
  rcases h with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, hs.trans l, hl.trans m, n⟩

theorem output_fit {K Y R R' Y' : PacketRequest m n k b}
    (hR : R = K.overlay Y)
    (hfit : OrdinaryRoomFits Q (R.withRoom R'.ordinary) R')
    (hbase : OrdinaryRoomFits C (Y.withRoom R'.ordinary) Y') :
    OrdinaryRoomFits Q (R.withRoom R'.ordinary) (R'.overlay Y') := by
  refine ⟨hfit.1, ?_, hfit.2.2⟩
  intro U hU hnot
  have hreq : R.ordinaryDomainRequirements = Y.ordinaryDomainRequirements := by rw [hR]; rfl
  have hn : U ∉ (Y.withRoom R'.ordinary).ordinaryDomainRequirements := by
    change U ∉ Y.ordinaryDomainRequirements
    rw [← hreq]
    exact hnot
  exact hbase.2.1 U hU hn

/-- The later source request of a polynomial family, on the room of the output
request, keeps the held demands of the source state.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem later_source_held {s : ℕ} {A : PacketTuple C s}
    {evalMap : ∀ i, LooseEvaluationMap C (A.core i)} {p : PacketPolynomial s} {D : PacketData C}
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    {K Y R' : PacketRequest m n k b} (O : OrdinaryRoom n b) (W : ℝ)
    (prepared : ((polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare
      (polyDemand A evalMap p D K)).Refines Y)
    (zeros : ListsFixedZeros C K)
    (held : HeldDemandsKept ((polyDemand A evalMap p D K).overlay Y) R') :
    HeldDemandsKept Y ((joinWithRoomFull Y
      ((polyOrdinaryFullMap (polySourceTuple A evalMap) p).prepare R') R' O).raiseSideWeight W) := by
  have next := polyNextRequest_held (A := A) (evalMap := evalMap) (p := p) (D := D) reads prepared zeros held
  exact ⟨next.words, ⟨next.items.labels, next.items.uses, next.items.normalizations,
    next.items.transitions, next.items.earlierTransitions⟩, next.entries⟩

end Hilbert16.PacketCalculus.PolyForwardFamilies
