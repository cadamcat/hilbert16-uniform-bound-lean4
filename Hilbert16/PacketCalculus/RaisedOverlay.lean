import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
/-!
# Overlay plans on a base request with a raised side weight

A derived packet prepares its finite demand and hands the base packet that
prepared request with a raised minimum side weight, chosen from the base
growth constant before any family. The overlay plan, its availability and its
anchor families are those of the blueprint overlay construction, with the
raised request in place of the prepared one at the initial plan; later
extensions use the prepared requests themselves.
Source: 04-calculus.tex:245–313,300–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The overlay plan on a base plan whose request has the controls of `R`
that a plan must respect. -/
def overlayBasePlan
    {C Q : PacketCore Tag F n b} {R base : PacketRequest m n k b}
    (P₀ : PlannedPacketRequest Q R)
    (P_C : PlannedPacketRequest C base)
    (h_ref : P₀.working.Refines P_C.working)
    (hbuf : base.angularBufferPowers = R.angularBufferPowers)
    (hsafe : base.safeIntervalLength = R.safeIntervalLength)
    (hcollar : base.collarWindowConstant = R.collarWindowConstant) :
    PlannedPacketRequest Q R where
  working := P₀.working.overlay P_C.working
  refines := PacketRequest.overlay_refines_left P₀.refines h_ref
  comparisons := P_C.comparisons
  comparisons_clockFree := P_C.comparisons_clockFree
  buffer_requests p hp := by
    change p ∈ P_C.working.angularBufferPowers
    apply P_C.buffer_requests
    rw [hbuf]
    exact hp
  safe_interval := by
    change P_C.working.safeIntervalLength ≤ R.safeIntervalLength
    exact P_C.safe_interval.trans (le_of_eq hsafe)
  collar_window := by
    change R.collarWindowConstant ≤ P_C.working.collarWindowConstant
    exact (le_of_eq hcollar.symm).trans P_C.collar_window
  truncation := P₀.truncation
  truncation_terms := P₀.truncation_terms
  child_use := P₀.child_use
  backgroundTruncation := P₀.backgroundTruncation
  backgroundTruncation_terms := P₀.backgroundTruncation_terms
  background_child_use := P₀.background_child_use

/-- Availability of an overlay plan whose initial base request `base R` is
refined by the prepared request `prep R`; later extensions follow the
blueprint overlay histories.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def raisedOverlayAvailability
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (P : PacketRestriction C Q)
    (src prep base : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (src_refines_prep : ∀ R : PacketRequest m n k b, (src R).Refines (prep R))
    (prep_refines_base : ∀ R : PacketRequest m n k b, (prep R).Refines (base R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (origins : OverlayHistory.ItemReceipt V src prep)
    (base_joins : ∀ R : PacketRequest m n k b, (base R).retainedJoins = (prep R).retainedJoins)
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (base R)).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (base R)).comparisons)
    (evalOfBase : ∀ {R O : PacketRequest m n k b} (hPO : (prep R).Refines O)
      {T : PacketTest F n b O},
      PacketEvaluation C T →
      PacketEvaluation Q
        (T.weaken (PacketRequest.overlay_refines_right ((src_refines_prep R).trans hPO))))
    (evalOfBase_lift : ∀ {R O : PacketRequest m n k b} (hPO : (prep R).Refines O)
      {T : PacketTest F n b O} (E : PacketEvaluation C T),
      (evalOfBase hPO E).lift = E.lift)
    (boundsOfHistory : ∀ (h : OverlayHistory V src prep),
      DifferentiatedPacketBounds (h.family src_refines_prep)
        (fun u => evalOfBase h.prep_refines ((V.state h.baseHistory).evaluation u)))
    (evalOfBase_cover : ∀ {R O : PacketRequest m n k b} (hPO : (prep R).Refines O)
      {T : PacketTest F n b O} (E : PacketEvaluation C T) (z : ℂ),
      T.CoverAt E.domain E.backgroundRawDomain z →
      (T.weaken (PacketRequest.overlay_refines_right ((src_refines_prep R).trans hPO))).CoverAt
        (evalOfBase hPO E).domain (evalOfBase hPO E).backgroundRawDomain z) :
    PacketAvailability Q plan_Q where
  History := OverlayHistory V src prep
  state h :=
    { request := h.workingRequest
      family := h.family src_refines_prep
      evaluation := fun u => evalOfBase h.prep_refines ((V.state h.baseHistory).evaluation u)
      bounds := boundsOfHistory h }
  free_rules h := V.free_rules h.baseHistory
  next h R' hr words := h.step prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  requested h R' hr words := h.step_requested src_refines src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  compatible h R' hr words := h.step_compatible src_refines prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  initial_joins R := by
    rw [hworking R]
    exact (V.initial_joins (base R)).trans
      ((base_joins R).trans (prep_controlsSame R).retainedJoins)
  extension_joins h R' hr words := h.step_joins prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  clock_expression h :=
    (h.family src_refines_prep).logarithm_comparisons
      ⟨m - 1, by have hpos := Q.firstBand.isLt; omega⟩
  gap_expressions h j l hjl := (h.family src_refines_prep).gap_comparisons j l hjl
  same_path h R' hr words := h.step_same_path src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  anchor h R' hr words := h.step_anchor src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  lifts h R' hr words := by
    dsimp only
    rw [evalOfBase_lift, evalOfBase_lift]
    exact h.step_base_lifts prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  joins h R' hr words sign j hj :=
    h.step_base_joins src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words) sign j hj
  join_collars h R' hr words sign j hj hm :=
    h.step_base_join_collars src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words) sign j hj hm
  collar_window h R' hr words := h.step_collar_window prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  through_anchors R T := by
    have hsmall : (plan_Q R).working.ordinary.smaller ⊆
        (plan_C (base R)).working.ordinary.smaller := by
      rw [hworking R]
      exact Set.Subset.rfl
    let T_base := T.ofRestrictionSmaller P hsmall
    obtain ⟨I_C, history_C, hh⟩ := V.through_anchors (base R) T_base
    have hPO : (prep R).Refines (plan_C (base R)).working :=
      (prep_refines_base R).trans (plan_C (base R)).refines
    have href_over : ((src R).overlay (plan_C (base R)).working).Refines
        (plan_C (base R)).working :=
      PacketRequest.overlay_refines_right ((src_refines_prep R).trans hPO)
    have href_Q : (plan_Q R).working.Refines (plan_C (base R)).working := by
      rw [hworking R]
      exact href_over
    have htaylor : (plan_Q R).working.taylorOrder =
        (plan_C (base R)).working.taylorOrder := by
      rw [hworking R]
      rfl
    have hlabels : (plan_Q R).working.labels ⊆
        ((src R).overlay (plan_C (base R)).working).labels := by
      rw [hworking R]
    have huses : ∀ u ∈ (plan_Q R).working.domainUses,
        u ∈ ((src R).overlay (plan_C (base R)).working).domainUses := by
      rw [hworking R]
      exact fun _ hu => hu
    have hBle : (plan_Q R).working.backstep ≤
        ((src R).overlay (plan_C (base R)).working).backstep :=
      le_of_eq (by rw [hworking R])
    let evalQ : ∀ q, PacketEvaluation Q ((I_C.family.test q).weaken href_Q) := fun q =>
      (evalOfBase hPO (I_C.evaluation q)).ofWeakenLabels href_over href_Q hlabels huses hBle
    have hevalQ_lift : ∀ q sign,
        (evalQ q).lift sign T_base.firstBand =
          (I_C.evaluation q).lift sign T_base.firstBand := by
      intro q sign
      change (evalOfBase hPO (I_C.evaluation q)).lift sign T_base.firstBand = _
      rw [evalOfBase_lift]
    let I₀ : IndependentAnchorTests T (plan_C (base R)).comparisons :=
      I_C.ofEvaluation href_Q htaylor rfl rfl rfl evalQ hevalQ_lift
        (I_C.coverage_transport href_Q evalQ fun q z hc =>
          (evalOfBase_cover hPO (I_C.evaluation q) z hc).ofFewerDemands
            ((I_C.family.test q).ownerRegion_weaken_mono href_Q href_over (by rw [hworking R]))
            hlabels huses)
    let I : IndependentAnchorTests T (plan_Q R).comparisons :=
      { I₀ with comparisons := (hcomparisons R).symm ▸ I₀.comparisons }
    let history : ℕ → OverlayHistory V src prep := fun q =>
      { request := R
        baseHistory := history_C q
        prep_refines := by
          rw [(hh q).1]
          exact hPO
        joins_eq := by
          rw [(hh q).1]
          exact (V.initial_joins (base R)).trans
            ((base_joins R).trans (prep_controlsSame R).retainedJoins) }
    refine ⟨I, history, fun q => ⟨?_, ?_, ?_⟩⟩
    · change (src R).overlay (V.state (history_C q)).request = (plan_Q R).working
      rw [(hh q).1, hworking R]
    · exact PacketTest.weaken_heq (hh q).1
        (by
          change (src R).overlay (V.state (history_C q)).request = (plan_Q R).working
          rw [(hh q).1, hworking R])
        (hh q).2.1
        ((history q).workingRequest_refines_base src_refines_prep)
        href_Q
    · dsimp only [I, I₀, IndependentAnchorTests.ofEvaluation, evalQ]
      rw [evalOfBase_lift, (hh q).2.2, PacketEvaluation.ofWeakenLabels_lift, evalOfBase_lift]

end Hilbert16.PacketCalculus
