import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Forward replies with numerical rate and gap thresholds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

/-- The selected response serves the original forward targets once its
own window and its differentiated bounds are ready on rate and gap
comparisons. Source: `04-calculus.tex:46–77,110–122`. -/
theorem response_at_rate_gap_targets_RateGapResponse
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (response : FlagPacketResponse A seed)
    (window : CommonFar A response.threshold)
    (bounds : CommonFar A response.bounds.threshold) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets response far := by
  refine ⟨⟨response.threshold.comparisons ++ response.bounds.threshold.comparisons⟩,
    window.append bounds,?_⟩
  intro i z ready
  obtain ⟨windowReady,boundsReady⟩ :=
    (RateThreshold.ready_append response.threshold response.bounds.threshold).mp ready.2.2
  constructor
  · intro past sign j
    have root := (response.full_forward_ray i z.re past windowReady sign).1
    rw [(response.family.test i).geometry.common_start sign j]
    rw [(response.family.test i).geometry.common_start sign C.firstBand] at root
    simpa only [Complex.ofReal_re] using root
  · have same := response.same_inputs i
    exact RateThreshold.ready_congr same.2.1 same.2.2.2.2.1 boundsReady

/-- On a family whose comparison expressions are rates and gaps, the
selected response's usual source-loss event yields the numerical losses
on the same evaluation and bounds. Source: `04-calculus.tex:110–122,407–429`. -/
theorem response_source_losses_of_rate_gap_family_RateGapResponse
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (response : FlagPacketResponse A seed)
    (rates : CommonFar response.family response.family.threshold) :
    ResponseSourceLosses response := by
  intro ε positive
  obtain ⟨K,H,expressions,loss⟩ := response.bounds.sourceLossEvent ε positive
  have far : CommonFar response.family H := by
    intro e he
    obtain ⟨t,ht,eq⟩ := expressions e he
    exact eq.symm ▸ rates t ht
  have nonneg := (loss K H le_rfl (fun _ h => h)).1
  let joined : RateThreshold m := ⟨response.bounds.threshold.comparisons ++ H.comparisons⟩
  exact ⟨K,H,nonneg,far,
    (loss K joined le_rfl (fun _ he => List.mem_append_right _ he)).2
      (fun _ he => List.mem_append_left _ he)⟩

/-- On a rate and gap family the original response's own comparisons,
differentiated bounds, and source-loss event give full forward service.
Source: `04-calculus.tex:46–77,110–122`. -/
theorem response_serves_rate_gap_family
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (response : FlagPacketResponse A seed) (rates : CommonFar A A.threshold) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets response far ∧
      ResponseSourceLosses response := by
  have inherited {H : RateThreshold m}
      (h : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
      CommonFar A H := by
    intro e he
    obtain ⟨t,ht,eq⟩ := h e he
    exact eq.symm ▸ rates t ht
  have family : CommonFar response.family response.family.threshold :=
    inherited response.family_threshold_expressions
  have bounds : CommonFar A response.bounds.threshold := by
    intro e he
    obtain ⟨t,ht,eq⟩ := response.bounds.threshold_expressions e he
    exact eq.symm ▸ family t ht
  obtain ⟨far,common,served⟩ :=
    response_at_rate_gap_targets_RateGapResponse response (inherited response.threshold_expressions) bounds
  exact ⟨far,common,served,response_source_losses_of_rate_gap_family_RateGapResponse response family⟩

#print axioms response_serves_rate_gap_family

end Hilbert16.CleanRoom
