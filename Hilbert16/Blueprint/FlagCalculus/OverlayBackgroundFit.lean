import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BackgroundFitTransport
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinSame
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Background fits of overlay histories

A later request of an overlay is prepared on the base core over the source request of the selected
history. The ordinary fit of the prepared request pays its background fit on the base core, and the
certified base request has paid the backgrounds which it already lists.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–57,141–158,280–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C Q : PacketCore Tag F n b}

/-- Room fits compose through a request with the same ordinary room.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
theorem OrdinaryRoomFits.trans_items {R₁ R₂ R₃ : PacketRequest m n k b}
    (same : R₁.ordinary = R₂.ordinary) (first : OrdinaryRoomFits C R₁ R₂)
    (second : OrdinaryRoomFits C R₂ R₃) : OrdinaryRoomFits C R₁ R₃ := by
  classical
  obtain ⟨labels₁, needs₁, items₁⟩ := first
  obtain ⟨labels₂, needs₂, items₂⟩ := second
  have room : closure R₁.ordinary.larger = closure R₂.ordinary.larger := by rw [same]
  refine ⟨?_, ?_, ?_⟩
  · intro sign α last added
    rcases added with ⟨asked, fresh⟩ | ⟨u, asked, fresh, reads⟩ | ⟨t, asked, fresh, terms⟩
    · by_cases old : (sign, α) ∈ R₂.labels
      · exact labels₁ sign α last (Or.inl ⟨old, fresh⟩)
      · exact room ▸ labels₂ sign α last (Or.inl ⟨asked, old⟩)
    · by_cases old : u ∈ R₂.domainUses
      · exact labels₁ sign α last (Or.inr (Or.inl ⟨u, old, fresh, reads⟩))
      · exact room ▸ labels₂ sign α last (Or.inr (Or.inl ⟨u, asked, old, reads⟩))
    · by_cases old : t ∈ R₂.transitions
      · exact labels₁ sign α last (Or.inr (Or.inr ⟨t, old, fresh, terms⟩))
      · exact room ▸ labels₂ sign α last (Or.inr (Or.inr ⟨t, asked, old, terms⟩))
  · intro U asked fresh
    by_cases old : U ∈ R₂.ordinaryDomainRequirements
    · exact needs₁ U old fresh
    · exact room ▸ needs₂ U asked old
  · intro U added
    rcases added with ⟨t, asked, fresh, reads⟩ | ⟨x, asked, fresh, reads⟩ | ⟨u, asked, fresh, reads⟩
    · by_cases old : t ∈ R₂.transitions
      · exact items₁ U (Or.inl ⟨t, old, fresh, reads⟩)
      · exact room ▸ items₂ U (Or.inl ⟨t, asked, old, reads⟩)
    · by_cases old : x ∈ R₂.labels
      · exact items₁ U (Or.inr (Or.inl ⟨x, old, fresh, reads⟩))
      · exact room ▸ items₂ U (Or.inr (Or.inl ⟨x, asked, old, reads⟩))
    · by_cases old : u ∈ R₂.domainUses
      · exact items₁ U (Or.inr (Or.inr ⟨u, old, fresh, reads⟩))
      · exact room ▸ items₂ U (Or.inr (Or.inr ⟨u, asked, old, reads⟩))

/-- A room which fits a request fits the join of that request with the old one. -/
theorem OrdinaryRoomFits.laterWordJoin {Y S : PacketRequest m n k b} {O : OrdinaryRoom n b}
    (fits : OrdinaryRoomFits C (Y.withRoom O) S) :
    OrdinaryRoomFits C (Y.withRoom O) ((laterWordRequestJoin Y S).withRoom O) := by
  obtain ⟨labels, needs, items⟩ := fits
  refine ⟨?_, fun U asked fresh => needs U ((List.mem_append.mp asked).resolve_left fresh) fresh, ?_⟩
  · intro sign α last added
    rcases added with ⟨asked, fresh⟩ | ⟨u, asked, fresh, reads⟩ | ⟨t, asked, fresh, terms⟩
    · exact labels sign α last (Or.inl ⟨(Finset.mem_union.mp asked).resolve_left fresh, fresh⟩)
    · exact labels sign α last (Or.inr (Or.inl ⟨u, (List.mem_append.mp asked).resolve_left fresh, fresh, reads⟩))
    · exact labels sign α last (Or.inr (Or.inr ⟨t, (List.mem_append.mp asked).resolve_left fresh, fresh, terms⟩))
  · intro U added
    rcases added with ⟨t, asked, fresh, reads⟩ | ⟨x, asked, fresh, reads⟩ | ⟨u, asked, fresh, reads⟩
    · exact items U (Or.inl ⟨t, (List.mem_append.mp asked).resolve_left fresh, fresh, reads⟩)
    · exact items U (Or.inr (Or.inl ⟨x, (Finset.mem_union.mp asked).resolve_left fresh, fresh, reads⟩))
    · exact items U (Or.inr (Or.inr ⟨u, (List.mem_append.mp asked).resolve_left fresh, fresh, reads⟩))

/-- Changing the two rooms keeps the other clauses of a refinement. -/
theorem PacketRequest.Refines.change_rooms {R S : PacketRequest m n k b} {O O' : OrdinaryRoom n b}
    (refines : R.Refines S) (small : O'.smaller ⊆ O.smaller) (large : O'.larger ⊆ O.larger) :
    (R.withRoom O).Refines (S.withRoom O') := by
  obtain ⟨labels, joins, words, uses, side, eps, transitions, normal, jet, taylor, back, _, _, needs⟩ := refines
  exact ⟨labels, joins, words, uses, side, eps, transitions, normal, jet, taylor, back, small, large, needs⟩

namespace OverlayHistory

variable {plan_C : ∀ R, PlannedPacketRequest C R} {V : PacketAvailability C plan_C}
  {src prep : PacketRequest m n k b → PacketRequest m n k b}

/-- The base continuation keeps the held demands on every ordinary room. -/
theorem step_demandsKept_withRoom (h : OverlayHistory V src prep)
    (src_refines_prep : ∀ R, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R, (prep R).ControlsSame R) (origins : ItemReceipt V src prep)
    {L : PacketRequest m n k b} (later : LaterRequestExtension h.workingRequest L)
    (held : HeldDemandsKept h.workingRequest L) (O : OrdinaryRoom n b) :
    HeldDemandsKept (V.state h.baseHistory).request
      ((laterWordRequestJoin (V.state h.baseHistory).request (prep L)).withRoom O) := by
  obtain ⟨words, ⟨labels, uses, normals, parents, transitions⟩, entries⟩ :=
    h.step_demandsKept src_refines_prep prep_controlsSame origins later held
  exact ⟨words, ⟨labels, uses, normals, parents, transitions⟩, entries⟩

/-- The ordinary fit of a later request of an overlay history pays its background fit, when the base
request has paid its own backgrounds and this law holds for its later requests.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–57,141–158,280–313. -/
theorem backgroundRoomFits_later (h : OverlayHistory V src prep)
    (atlas : Q.backgroundAtlas = C.backgroundAtlas)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (src_refines_prep : ∀ R, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R, (prep R).ControlsSame R) (tr : OverlayTransitions src prep)
    (origins : ItemReceipt V src prep)
    (hprep : PreparationRoomFit C Q prep) (hsrc : SourceRoomFit Q src prep)
    (paid : BackgroundRoomFits C (PacketRequest.empty (V.state h.baseHistory).request.ordinary)
      (V.state h.baseHistory).request)
    (law : ∀ B : PacketRequest m n k b, LaterRequestExtension (V.state h.baseHistory).request B →
      HeldDemandsKept (V.state h.baseHistory).request B →
      OrdinaryRoomFits C ((V.state h.baseHistory).request.withRoom B.ordinary) B →
        BackgroundRoomFits C ((V.state h.baseHistory).request.withRoom B.ordinary) B)
    {L : PacketRequest m n k b} (later : LaterRequestExtension h.workingRequest L)
    (held : HeldDemandsKept h.workingRequest L)
    (fit : OrdinaryRoomFits Q (h.workingRequest.withRoom L.ordinary) L) :
    BackgroundRoomFits Q (h.workingRequest.withRoom L.ordinary) L := by
  let Y := (V.state h.baseHistory).request
  have small : L.ordinary.smaller ⊆ Y.ordinary.smaller := later.1.2.2.2.2.2.2.2.2.2.2.2.1
  have large : L.ordinary.larger ⊆ Y.ordinary.larger := later.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have step : h.request.Refines L :=
    (PacketRequest.overlay_refines_left (src_refines _) ((src_refines_prep _).trans h.prep_refines)).trans later.1
  have prepared : (prep h.request).Refines (Y.withRoom L.ordinary) :=
    h.prep_refines.change_rooms (O := (prep h.request).ordinary)
      (small.trans h.prep_refines.2.2.2.2.2.2.2.2.2.2.2.1)
      (large.trans h.prep_refines.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have planned := hsrc h.request _ prepared
  have output : OrdinaryRoomFits Q (h.request.overlay (Y.withRoom L.ordinary)) L :=
    OrdinaryRoomFits.trans_items (R₂ := (src h.request).overlay (Y.withRoom L.ordinary)) rfl
      ⟨planned.1, fun _ asked fresh => (fresh asked).elim, planned.2.2⟩ fit
  have source := (hprep.prepare_roomFits h.request L _ step output prepared).laterWordJoin
  have joined := LaterRequestExtension.of_controlsSame
    (PacketRequest.overlay_controls (src h.request) Y) (prep_controlsSame L).symm later (h.kept tr later)
  have extension : LaterRequestExtension Y ((laterWordRequestJoin Y (prep L)).withRoom L.ordinary) :=
    ⟨joined.1.change_rooms (O := Y.ordinary) small large, joined.2⟩
  have lists := (src_refines L).trans (src_refines_prep L)
  exact backgroundRoomFits_of_prepared (C := C) (R := h.workingRequest.withRoom L.ordinary) (Y := Y)
    (B := (laterWordRequestJoin Y (prep L)).withRoom L.ordinary) atlas (closure_mono large) paid
    (law _ extension (h.step_demandsKept_withRoom src_refines_prep prep_controlsSame origins later held _) source)
    (fun t asked => List.mem_append_right _ (lists.2.2.2.2.2.2.1 t asked))
    (fun u asked => List.mem_append_right _ (lists.2.2.2.1 u asked))

/-- The certified families which a production carries to an overlay availability have the background
law for later requests, when the production has it.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–57,141–158,280–313. -/
theorem certifiedBackground_later {plan_Q : ∀ R, PlannedPacketRequest Q R} {V' : PacketAvailability Q plan_Q}
    (U : UniformForwardAnchorProduction C plan_C V)
    (law : ∀ (Y : PacketRequest m n k b) (S : SelectedHistoryFamily V U.rateConstant Y), U.certified Y S →
      ∀ B : PacketRequest m n k b, LaterRequestExtension Y B → HeldDemandsKept Y B →
        OrdinaryRoomFits C (Y.withRoom B.ordinary) B → BackgroundRoomFits C (Y.withRoom B.ordinary) B)
    (toOverlay : V'.History → OverlayHistory V src prep)
    (requests : ∀ h, (V'.state h).request = (toOverlay h).workingRequest)
    (atlas : Q.backgroundAtlas = C.backgroundAtlas)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (src_refines_prep : ∀ R, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R, (prep R).ControlsSame R) (tr : OverlayTransitions src prep)
    (origins : ItemReceipt V src prep)
    (hprep : PreparationRoomFit C Q prep) (hsrc : SourceRoomFit Q src prep)
    (growth : PacketRequest m n k b → ℝ) (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily V' U.rateConstant R)
    (certified : U.TransportCertificate (V' := V') (fun h => (toOverlay h).baseHistory) U.rateConstant growth R S)
    (L : PacketRequest m n k b) (later : LaterRequestExtension R L) (held : HeldDemandsKept R L)
    (fit : OrdinaryRoomFits Q (R.withRoom L.ordinary) L) :
    BackgroundRoomFits Q (R.withRoom L.ordinary) L := by
  obtain ⟨⟨Y, S₀, image, old⟩, _⟩ := certified
  have base : (V.state (toOverlay (S.history 0)).baseHistory).request = Y :=
    (congrArg (fun h => (V.state h).request) (image.1 0)).trans (S₀.request 0)
  have working : (toOverlay (S.history 0)).workingRequest = R :=
    (requests (S.history 0)).symm.trans (S.request 0)
  subst base
  rw [← working] at later held fit ⊢
  exact (toOverlay (S.history 0)).backgroundRoomFits_later atlas src_refines src_refines_prep
    prep_controlsSame tr origins hprep hsrc (U.certified_background _ S₀ old) (law _ S₀ old) later held fit

end OverlayHistory

#print axioms OrdinaryRoomFits.trans_items
#print axioms OrdinaryRoomFits.laterWordJoin
#print axioms OverlayHistory.backgroundRoomFits_later
#print axioms OverlayHistory.certifiedBackground_later

end Hilbert16.Blueprint
