import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawOperationAppend
import Hilbert16.CleanRoom.Tools.JointLawResponseOnSelectedTests
import Hilbert16.FramePolynomial.Pending.FrameEstimatesOverlay
/-! # Prepared frames of a joint response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C}
  {R W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι}
  {seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)}
  {far : RateThreshold m} {G : Fin t → PacketRequest m n k b → ℝ}

/-- Read the original raw domains, coverage thresholds and numerical bounds
alongside the prepared frame. The request restriction keeps the actual
carry of each native response.
Source: 03-separation.tex:91–112,149–172; 04-calculus.tex:95–127,291–307. -/
theorem JointResponseOn.prepared_frame_with_native_responses (fit : R.Refines W)
    {T : ControlledPacketTests F b W ι} (response : JointResponseOn A T Y seed far R G) :
    ∃ (O : ∀ e, FlagPacketResponse A (seed e))
      (E : ∀ e i, PacketEvaluation (Y e).core
        ((T.weaken (PacketRequest.frameOverlay_refines_right fit) rfl).test i))
      (J : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right fit) rfl)
        t Y E (fun _ _ _ _ => True)),
      J.growthBound = G ∧ (∀ e i sign j, (E e i).lift sign j = (seed e i).lift sign j) ∧
      (∀ e, (O e).family = T ∧ ResponseAtTargets (O e) far ∧ ResponseSourceLosses (O e)) ∧
      (∀ i u, (A.test i).workingAnchor - W.backstep ≤ u → RateReady A.threshold (A.test i).path u →
        far.Ready (A.test i).path u → J.commonThreshold.Ready (T.test i).path u) ∧
      (∀ e i c, (J.evaluation e i).cutoffDomain c = ((O e).evaluation i).cutoffDomain c ∧
        ∀ word z, ((J.evaluation e i).cutoff c).jet word z = (((O e).evaluation i).cutoff c).jet word z) ∧
      FrameRatePairLosses J ∧ FrameRateSourceLosses J ∧
      (∀ e i, (J.evaluation e i).domain = ((O e).evaluation i).domain ∧
        (J.evaluation e i).backgroundRawDomain = ((O e).evaluation i).backgroundRawDomain ∧
        (J.evaluation e i).coverageThreshold = ((O e).evaluation i).coverageThreshold) ∧
      ∀ e, (J.bounds e).threshold = (O e).bounds.threshold := by
  obtain ⟨E, B, O, hO, ready, pairs, growth⟩ := response
  have self : T.weaken (PacketRequest.frameOverlay_refines_right W.refines_refl) rfl = T := by
    change T.weaken W.refines_refl rfl = T
    exact family_self T
  have evaluation_lift (e : Fin t) {U : ControlledPacketTests F b W ι}
      (ev : ∀ i, PacketEvaluation (Y e).core (U.test i))
      (family_eq : U = T) (evaluation_eq : HEq ev (B.evaluation e))
      (i : ι) (sign : Bool) (j : Fin m) :
      (ev i).lift sign j = (B.evaluation e i).lift sign j := by
    subst U
    rw [eq_of_heq evaluation_eq]
  have self_loss (e : Fin t) {U : ControlledPacketTests F b W ι}
      (ev : ∀ i, PacketEvaluation (Y e).core (U.test i)) (B₀ : DifferentiatedPacketBounds U ev)
      (family_eq : U = T) (evaluation_eq : HEq ev (B.evaluation e))
      (bounds_eq : HEq B₀ (B.bounds e)) (loss : NumericalSourceLossesOn ev B₀) :
      NumericalSourceLossesOn (B.evaluation e) (B.bounds e) := by
    subst U
    have same := eq_of_heq evaluation_eq
    subst ev
    exact (eq_of_heq bounds_eq) ▸ loss
  have transport (U : ControlledPacketTests F b W ι) (h : U = T) :
      ∃ (E' : ∀ e i, PacketEvaluation (Y e).core (U.test i))
        (B' : FrameEstimates U t Y E' (fun _ _ _ _ => True)),
        GrowthOn R G B'.evaluation ∧ B'.commonThreshold = B.commonThreshold ∧ FrameRatePairLosses B' ∧
          FrameRateSourceLosses B' ∧
          (∀ e, HEq (O e).evaluation (B'.evaluation e)) ∧
          (∀ e, (B'.bounds e).threshold = (O e).bounds.threshold) ∧
          ∀ e i sign j, (E' e i).lift sign j = (seed e i).lift sign j := by
    subst U
    refine ⟨E, B, growth, rfl, pairs, fun e => ?_, fun e => (hO e).2.1, fun e => ?_, fun e i sign j => ?_⟩
    · exact self_loss e _ _ (hO e).1 (hO e).2.1 (hO e).2.2.1 (hO e).2.2.2.2
    · have threshold {V : ControlledPacketTests F b W ι}
          {values : ∀ i, PacketEvaluation (Y e).core (V.test i)} (U : DifferentiatedPacketBounds V values)
          (same : V = T) (actual : HEq values (B.evaluation e)) (bounds : HEq U (B.bounds e)) :
          U.threshold = (B.bounds e).threshold := by
        subst V
        obtain rfl := eq_of_heq actual
        rw [eq_of_heq bounds]
      exact (threshold (O e).bounds (hO e).1 (hO e).2.1 (hO e).2.2.1).symm
    · exact (B.same_lifts e i sign j).symm.trans
        ((evaluation_lift e (O e).evaluation (hO e).1 (hO e).2.1 i sign j).symm.trans
          ((O e).lifts i sign j))
  obtain ⟨E', B', growth', cut, pairBase, selfBase, evaluation_eq, nativeBounds, lifts⟩ := transport _ self
  obtain ⟨J, _, actual, common, _, _, _, bounds, transfer, transferSelf⟩ :=
    B'.overlay_mono_output T W.refines_refl fit
  let J' : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right fit) rfl)
      t Y (fun e i => (E' e i).weaken (PacketRequest.frameOverlay_mono_left W fit))
      (fun _ _ _ _ => True) := { J with
    growthBound := G
    growth := by
      intro e L hL
      have h := FrameEstimateRestriction.packetLabelGrowth_refines T
        (PacketRequest.frameOverlay_refines_right fit)
        (PacketRequest.frameOverlay_mono_left W fit) rfl rfl (growth' e L hL)
      simpa only [actual] using h }
  refine ⟨O, _, J', rfl, lifts, fun e => ⟨(hO e).1, (hO e).2.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u start atRates atFar
    change J.commonThreshold.Ready (T.test i).path u
    rw [common, cut]
    exact ready i u start atRates atFar
  · intro e i c
    change (J.evaluation e i).cutoffDomain c = ((O e).evaluation i).cutoffDomain c ∧ _
    rw [actual]
    have compare {U V : ControlledPacketTests F b W ι}
        (f : ∀ i, PacketEvaluation (Y e).core (U.test i))
        (g : ∀ i, PacketEvaluation (Y e).core (V.test i)) (same : U = V) (evaluations : HEq f g) :
        (f i).cutoffDomain c = (g i).cutoffDomain c ∧
          ∀ word z, ((f i).cutoff c).jet word z = ((g i).cutoff c).jet word z := by
      subst V
      rw [eq_of_heq evaluations]
      exact ⟨rfl, fun _ _ => rfl⟩
    exact compare _ _ (self.trans (hO e).1.symm) (evaluation_eq e).symm
  · intro ε positive
    obtain ⟨c, H, hc, numerical, losses⟩ := pairBase ε positive
    refine ⟨c, H, hc, numerical, fun e e' src => ?_⟩
    let tail : RateThreshold m :=
      ⟨(B'.bounds e).threshold.comparisons ++ (B'.bounds e').threshold.comparisons ++ H.comparisons⟩
    have moved := transfer e e' tail ε c (losses e e') src
    have threshold : tail =
        ⟨(J.bounds e).threshold.comparisons ++ (J.bounds e').threshold.comparisons ++ H.comparisons⟩ := by
      rw [bounds e, bounds e']
    rw [threshold] at moved
    exact moved
  · intro e ε positive
    obtain ⟨c, H, hc, numerical, losses⟩ := selfBase e ε positive
    let tail : RateThreshold m := ⟨(B'.bounds e).threshold.comparisons ++ H.comparisons⟩
    have moved := transferSelf e tail ε c losses
    have threshold : tail = ⟨(J.bounds e).threshold.comparisons ++ H.comparisons⟩ := by rw [bounds e]
    rw [threshold] at moved
    exact ⟨c, H, hc, numerical, moved⟩
  · intro e i
    change (J.evaluation e i).domain = ((O e).evaluation i).domain ∧
      (J.evaluation e i).backgroundRawDomain = ((O e).evaluation i).backgroundRawDomain ∧
      (J.evaluation e i).coverageThreshold = ((O e).evaluation i).coverageThreshold
    rw [actual]
    have compare {V V' : ControlledPacketTests F b W ι}
        (f : ∀ i, PacketEvaluation (Y e).core (V.test i))
        (g : ∀ i, PacketEvaluation (Y e).core (V'.test i)) (same : V = V') (evaluations : HEq f g) :
        (f i).domain = (g i).domain ∧ (f i).backgroundRawDomain = (g i).backgroundRawDomain ∧
          (f i).coverageThreshold = (g i).coverageThreshold := by
      subst V'
      rw [eq_of_heq evaluations]
      exact ⟨rfl, rfl, rfl⟩
    exact compare _ _ (self.trans (hO e).1.symm) (evaluation_eq e).symm
  · intro e
    exact (bounds e).trans (nativeBounds e)

/-- The joint response supplies its selected common tests and their prepared frame. -/
theorem JointResponse.prepared_frame_with_native_responses (fit : R.Refines W)
    (response : JointResponse A Y seed far R G) :
    ∃ (T : ControlledPacketTests F b W ι) (O : ∀ e, FlagPacketResponse A (seed e))
      (E : ∀ e i, PacketEvaluation (Y e).core
        ((T.weaken (PacketRequest.frameOverlay_refines_right fit) rfl).test i))
      (J : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right fit) rfl)
        t Y E (fun _ _ _ _ => True)),
      J.growthBound = G ∧ (∀ e i sign j, (E e i).lift sign j = (seed e i).lift sign j) ∧
      (∀ e, (O e).family = T ∧ ResponseAtTargets (O e) far ∧ ResponseSourceLosses (O e)) ∧
      (∀ i u, (A.test i).workingAnchor - W.backstep ≤ u → RateReady A.threshold (A.test i).path u →
        far.Ready (A.test i).path u → J.commonThreshold.Ready (T.test i).path u) ∧
      (∀ e i c, (J.evaluation e i).cutoffDomain c = ((O e).evaluation i).cutoffDomain c ∧
        ∀ word z, ((J.evaluation e i).cutoff c).jet word z = (((O e).evaluation i).cutoff c).jet word z) ∧
      FrameRatePairLosses J ∧ FrameRateSourceLosses J ∧
      (∀ e i, (J.evaluation e i).domain = ((O e).evaluation i).domain ∧
        (J.evaluation e i).backgroundRawDomain = ((O e).evaluation i).backgroundRawDomain ∧
        (J.evaluation e i).coverageThreshold = ((O e).evaluation i).coverageThreshold) ∧
      ∀ e, (J.bounds e).threshold = (O e).bounds.threshold := by
  obtain ⟨T, response⟩ := JointResponse.on_iff_exists.mp response
  obtain ⟨O, E, J, properties⟩ := response.prepared_frame_with_native_responses fit
  exact ⟨T, O, E, J, properties⟩

/-- Read the old response on its requested overlay with the datum's growth
function. The restriction keeps the cutoff domains and jets of the actual
member responses and the old common readiness implication.
Source: 03-separation.tex:91–112,149–172; 04-calculus.tex:95–127,291–307. -/
theorem JointResponse.prepared_frame_with_responses (fit : R.Refines W)
    (response : JointResponse A Y seed far R G) :
    ∃ (T : ControlledPacketTests F b W ι) (O : ∀ e, FlagPacketResponse A (seed e))
      (E : ∀ e i, PacketEvaluation (Y e).core
        ((T.weaken (PacketRequest.frameOverlay_refines_right fit) rfl).test i))
      (J : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right fit) rfl)
        t Y E (fun _ _ _ _ => True)),
      J.growthBound = G ∧ (∀ e i sign j, (E e i).lift sign j = (seed e i).lift sign j) ∧
      (∀ e, (O e).family = T ∧ ResponseAtTargets (O e) far ∧ ResponseSourceLosses (O e)) ∧
      (∀ i u, (A.test i).workingAnchor - W.backstep ≤ u → RateReady A.threshold (A.test i).path u →
        far.Ready (A.test i).path u → J.commonThreshold.Ready (T.test i).path u) ∧
      (∀ e i c, (J.evaluation e i).cutoffDomain c = ((O e).evaluation i).cutoffDomain c ∧
        ∀ word z, ((J.evaluation e i).cutoff c).jet word z = (((O e).evaluation i).cutoff c).jet word z) ∧
      FrameRatePairLosses J ∧ FrameRateSourceLosses J := by
  obtain ⟨T, O, E, J, growth, lifts, replies, forward, cutoff, pairs, own, _, _⟩ :=
    response.prepared_frame_with_native_responses fit
  exact ⟨T, O, E, J, growth, lifts, replies, forward, cutoff, pairs, own⟩

/-- Read the old response's frame on its requested overlay at the growth
constants of the selected datums. -/
theorem JointResponse.prepared_frame (fit : R.Refines W)
    (response : JointResponse A Y seed far R G) :
    ∃ (T : ControlledPacketTests F b W ι)
      (E : ∀ e i, PacketEvaluation (Y e).core
        ((T.weaken (PacketRequest.frameOverlay_refines_right fit) rfl).test i))
      (J : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right fit) rfl)
        t Y E (fun _ _ _ _ => True)),
      J.growthBound = G ∧ ∀ e i sign j, (E e i).lift sign j = (seed e i).lift sign j := by
  obtain ⟨T, _, E, J, growth, lifts, _⟩ := response.prepared_frame_with_responses fit
  exact ⟨T, E, J, growth, lifts⟩

#print axioms JointResponseOn.prepared_frame_with_native_responses
#print axioms JointResponse.prepared_frame_with_native_responses
#print axioms JointResponse.prepared_frame_with_responses
#print axioms JointResponse.prepared_frame

end Hilbert16.CleanRoom.JointGrowth
