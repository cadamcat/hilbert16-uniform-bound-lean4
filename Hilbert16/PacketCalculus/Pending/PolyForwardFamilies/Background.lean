import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.BackgroundFitTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Properties
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Requests
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
/-! # Background fits on certified polynomial families

The certified source state pays the background items which it already lists.
A later output request is prepared on the source, where the ordinary fit of the
prepared request pays its background items.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  {A : PacketTuple C s} {evalMap : ∀ i, LooseEvaluationMap C (A.core i)}
  {p : PacketPolynomial s} {D : PacketData C}
  (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)

/-- A certified polynomial request is the overlay of a history's demand on the
request of its certified source family. -/
theorem certified_request {R : PacketRequest m n k b}
    {S : SelectedHistoryFamily (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R}
    (cert : certified (A := A) (evalMap := evalMap) (p := p) (D := D) reads R S) :
    ∃ (K Y : PacketRequest m n k b)
      (S₀ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y),
      D.uniform_forward_anchors.certified Y S₀ ∧ ListsFixedZeros C K ∧
      R = (polyDemand A evalMap p D K).overlay Y ∧
      ((map (A := A) (evalMap := evalMap) (p := p)).prepare (polyDemand A evalMap p D K)).Refines Y := by
  obtain ⟨⟨Y, S₀, image, hc⟩, _⟩ := cert
  let h₀ : PolyHistory A evalMap p D := S.history 0
  have hbase : h₀.baseHistory = S₀.history 0 := image.1 0
  have hY : (D.availability.state h₀.baseHistory).request = Y := by rw [hbase]; exact S₀.request 0
  refine ⟨h₀.request, Y, S₀, hc, h₀.zeros, ?_, ?_⟩
  · have h := S.request 0
    change (polyDemand A evalMap p D h₀.request).overlay (D.availability.state h₀.baseHistory).request = R at h
    rw [hY] at h
    exact h.symm
  · have h := h₀.prep_refines
    rw [hY] at h
    exact h

/-- The room of a certified polynomial family fits its background labels.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158. -/
theorem certified_background :
    CertifiedBackground (certified (A := A) (evalMap := evalMap) (p := p) (D := D) reads) := by
  intro R S cert
  obtain ⟨K, Y, S₀, hc, _, hR, prepared⟩ := certified_request reads cert
  have paid := ((polyDemand_refines (A := A) (evalMap := evalMap) (p := p) (D := D) K).trans
    ((map (A := A) (evalMap := evalMap) (p := p)).refines _)).trans prepared
  subst hR
  exact backgroundRoomFits_of_source (C := C) (Y := Y) rfl Subset.rfl
    (D.uniform_forward_anchors.certified_background Y S₀ hc) paid.2.2.2.2.2.2.1 paid.2.2.2.1

/-- On a certified polynomial room the ordinary fit of a later request pays its
background fit.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–313. -/
theorem certified_background_later {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R)
    (cert : certified (A := A) (evalMap := evalMap) (p := p) (D := D) reads R S)
    (Q : PacketRequest m n k b) (ext : LaterRequestExtension R Q) (held : HeldDemandsKept R Q)
    (fit : OrdinaryRoomFits (polyOrdinaryTerminalCore A p) (R.withRoom Q.ordinary) Q) :
    BackgroundRoomFits (polyOrdinaryTerminalCore A p) (R.withRoom Q.ordinary) Q := by
  obtain ⟨K, Y, S₀, hc, zeros, hR, prepared⟩ := certified_request reads cert
  let M := map (A := A) (evalMap := evalMap) (p := p)
  have first : (M.prepare K).Refines Y :=
    (M.prepare_growthExtension K _ (polyDemand_growthExtension K)).refines.trans prepared
  have demand : K.Refines R := by
    rw [hR]
    exact PacketRequest.overlay_refines_left (polyDemand_refines K) ((M.refines _).trans prepared)
  have later : K.Refines Q := demand.trans ext.1
  have small : Q.ordinary.smaller ⊆ Y.ordinary.smaller := by
    have h := ext.1.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hR] at h
    exact h
  have large : Q.ordinary.larger ⊆ Y.ordinary.larger := by
    have h := ext.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hR] at h
    exact h
  have roomed : (M.prepare K).Refines (Y.withRoom Q.ordinary) := refines_withRoom first _ small large
  have output : OrdinaryRoomFits (polyOrdinaryTerminalCore A p) (K.overlay (Y.withRoom Q.ordinary)) Q := by
    rw [hR] at fit
    exact fit
  have inside := M.prepare_keepsIn K Q (Y.withRoom Q.ordinary) later Subset.rfl Subset.rfl output roomed
  have source : OrdinaryRoomFits C (Y.withRoom Q.ordinary) (M.prepare Q) :=
    M.prepare_roomFit.prepare_roomFits K Q _ later output roomed
  let J := (joinWithRoomFull Y (M.prepare Q) Q Q.ordinary).raiseSideWeight (polyDemandRaise A evalMap p D Q)
  have joined : (M.prepare Q).Refines J :=
    (joinWithRoomFull_refines_right Y (M.prepare Q) Q Q.ordinary inside.1 inside.2).trans
      (PacketRequest.growthExtension_raiseSideWeight _ _).refines
  have extension : LaterRequestExtension Y J := by
    have controls : R.NumericalControlsSame Y := by rw [hR]; exact PacketRequest.overlay_controls _ _
    have kept : Y.KeepsJoinedTransitions (M.prepare Q) := by
      rw [hR] at ext
      exact (M.prepare_transitions Q K).keeps (P := K.overlay Y) (P' := Q) ext.2.2.2.2.2.2 Finset.Subset.rfl
        first.2.2.2.2.2.2.1
    have plain := later_join_loose Q.ordinary controls (M.controlsLoose Q) ext small large kept
    exact ⟨plain.1.trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines, plain.2⟩
  have fitted : OrdinaryRoomFits C (Y.withRoom J.ordinary) J :=
    roomFits_joinWithRoomFull_of_prep Q.ordinary source fit (by rw [hR]; rfl)
  have paid : BackgroundRoomFits C (Y.withRoom J.ordinary) J :=
    D.uniform_forward_anchors.certified_background_later Y S₀ hc J extension
      (later_source_held (D := D) reads Q.ordinary _ prepared zeros (by rw [hR] at held; exact held)) fitted
  have lists := (M.refines Q).trans joined
  exact backgroundRoomFits_of_prepared (C := C) (Y := Y) (B := J) rfl (closure_mono large)
    (D.uniform_forward_anchors.certified_background Y S₀ hc) paid lists.2.2.2.2.2.2.1 lists.2.2.2.1

#print axioms certified_background
#print axioms certified_background_later

end Hilbert16.PacketCalculus.PolyForwardFamilies
