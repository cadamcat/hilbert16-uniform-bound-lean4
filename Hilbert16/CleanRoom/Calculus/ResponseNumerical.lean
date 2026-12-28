import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.CleanRoom.Calculus.ResponseBackstep
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Numerical readiness of the actual narrowed response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The response's real ray starts every one of its coupled angular rooms at the
ready columns. The bounds then apply there using the same real path.
Source: `04-calculus.tex:46–77,95–122`, `03-separation.tex:91–109`. -/
theorem FlagPacketResponse.at_rate_thresholds (O : FlagPacketResponse A seed)
    (response : CommonFar A O.threshold) (bounds : CommonFar O.family O.bounds.threshold) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far := by
  have onFamily : CommonFar A O.bounds.threshold := bounds
  refine ⟨⟨O.threshold.comparisons ++ O.bounds.threshold.comparisons⟩, response.append onFamily, ?_⟩
  intro i z target
  have left : O.threshold.Ready (A.test i).path z.re :=
    fun e he => target.2.2 e (List.mem_append_left _ he)
  have right : O.bounds.threshold.Ready (A.test i).path z.re :=
    fun e he => target.2.2 e (List.mem_append_right _ he)
  refine ⟨fun past sign j => ?_, (PacketTest.SameInputs.ready_iff (O.same_inputs i) O.bounds.threshold z.re).mpr right⟩
  have room := (O.full_forward_ray i z.re past left sign).1
  simpa only [(O.family.test i).geometry.common_start, Complex.ofReal_re] using room

/-- If the evaluated family's comparisons are all rates and gaps, its source-loss
event only adds numerical thresholds. Keep the same base threshold and the exact source
terms and normalizations of the evaluated response. Source: `04-calculus.tex:59–77,115–122`.
-/
theorem numericalSourceLosses_of_rate_family (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (family : CommonFar A A.threshold) :
    NumericalSourceLossesOn E B := by
  intro accuracy positive
  obtain ⟨K, H, named, event⟩ := B.sourceLossEvent accuracy positive
  have numerical : CommonFar A H := by
    intro e mem
    obtain ⟨d, hd, names⟩ := named e mem
    rw [names]
    exact family d hd
  let joined : RateThreshold m := ⟨B.threshold.comparisons ++ H.comparisons⟩
  have ready := event (max 0 K) joined (le_max_right _ _) (fun e mem => List.mem_append_right _ mem)
  exact ⟨max 0 K, H, ready.1, numerical, ready.2 (fun e mem => List.mem_append_left _ mem)⟩

/-- Source losses for fixed terms hold under any cut that implies the
original cut on each member's path. -/
theorem _root_.Hilbert16.Blueprint.NumericalSourceLossBounds.imp_cut
    {E : ∀ i, PacketEvaluation C (A.test i)} {U : UniformPacketBounds A E}
    {D : FixedSourceLossData A E U} {epsilon K : ℝ} {H H' : RateThreshold m}
    (loss : NumericalSourceLossBounds A E U D epsilon K H)
    (imp : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) :
    NumericalSourceLossBounds A E U D epsilon K H' where
  cost_large s z hz hr := loss.cost_large s z hz (imp _ _ hr)
  cutoff_raw_loss s hn sign α word hw z hz hr :=
    loss.cutoff_raw_loss s hn sign α word hw z hz (imp _ _ hr)
  cutoff_background_raw_loss s hn sign j α l hl word hw z hz hr :=
    loss.cutoff_background_raw_loss s hn sign j α l hl word hw z hz (imp _ _ hr)
  cutoff_background_loss s hn l word hw z hz hr :=
    loss.cutoff_background_loss s hn l word hw z hz (imp _ _ hr)
  cutoff_rule_loss s c r hr hd hl cos hc mechanism word hw z hz hready :=
    loss.cutoff_rule_loss s c r hr hd hl cos hc mechanism word hw z hz (imp _ _ hready)
  cutoff_normalization_loss s hn r hr band word hw z hz hready :=
    loss.cutoff_normalization_loss s hn r hr band word hw z hz (imp _ _ hready)
  cutoff_scale_loss s hn sign j l hjl z hz hr :=
    loss.cutoff_scale_loss s hn sign j l hjl z hz (imp _ _ hr)
  join_normalization_loss s j hs r hr band word hw z hz hready :=
    loss.join_normalization_loss s j hs r hr band word hw z hz (imp _ _ hready)
  later_join_normalization_loss s j hs r hr band word hw z hz hready :=
    loss.later_join_normalization_loss s j hs r hr band word hw z hz (imp _ _ hready)
  join_factor_loss s j hs z hz hr := loss.join_factor_loss s j hs z hz (imp _ _ hr)

#print axioms FlagPacketResponse.at_rate_thresholds
#print axioms numericalSourceLosses_of_rate_family
#print axioms NumericalSourceLossBounds.imp_cut

end Hilbert16.CleanRoom
