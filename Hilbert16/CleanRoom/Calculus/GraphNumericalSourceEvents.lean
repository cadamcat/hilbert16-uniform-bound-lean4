import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Rate and gap tails of numerical source estimates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (T.test i)}

/-- A larger additive allowance and more readiness comparisons retain all bounds at
the same numerical source and loss level. Source: `04-calculus.tex:59–77,407–429`. -/
theorem numericalSourceLoss_weaken {B : UniformPacketBounds T E}
    {D : FixedSourceLossData T E B} {ε K K' : ℝ} {H H' : RateThreshold m}
    (loss : NumericalSourceLossBounds T E B D ε K H) (larger : K ≤ K')
    (contains : ∀ e ∈ H.comparisons, e ∈ H'.comparisons) :
    NumericalSourceLossBounds T E B D ε K' H' := by
  have ready (i : ι) (u : ℝ) (h : H'.Ready (T.test i).path u) : H.Ready (T.test i).path u :=
    fun e he => h e (contains e he)
  refine {
    cost_large := fun src z hz hr => loss.cost_large src z hz (ready _ _ hr)
    cutoff_raw_loss := fun src hn sign α word hw z hz hr dem dom =>
      (loss.cutoff_raw_loss src hn sign α word hw z hz (ready _ _ hr) dem dom).trans (by gcongr)
    cutoff_background_raw_loss := fun src hn sign j α l hl word hw z hz hr dem dom =>
      (loss.cutoff_background_raw_loss src hn sign j α l hl word hw z hz (ready _ _ hr) dem dom).trans (by gcongr)
    cutoff_background_loss := fun src hn l word hw z hz hr =>
      (loss.cutoff_background_loss src hn l word hw z hz (ready _ _ hr)).trans (by gcongr)
    cutoff_rule_loss := fun src q j hq hd hl cos hc hs word hw z hz hr =>
      (loss.cutoff_rule_loss src q j hq hd hl cos hc hs word hw z hz (ready _ _ hr)).trans (by gcongr)
    cutoff_normalization_loss := fun src hn r hr band word hw z hz hready =>
      (loss.cutoff_normalization_loss src hn r hr band word hw z hz (ready _ _ hready)).trans (by gcongr)
    cutoff_scale_loss := fun src hn sign j l hjl z hz hready dom =>
      (loss.cutoff_scale_loss src hn sign j l hjl z hz (ready _ _ hready) dom).trans (by gcongr)
    join_normalization_loss := fun src j hj r hr band word hw z hz hready hn =>
      (loss.join_normalization_loss src j hj r hr band word hw z hz (ready _ _ hready) hn).trans (by gcongr)
    later_join_normalization_loss := fun src j hj r hr band word hw z hz hready hn =>
      (loss.later_join_normalization_loss src j hj r hr band word hw z hz (ready _ _ hready) hn).trans (by gcongr)
    join_factor_loss := fun src j hj z hz hready =>
      (loss.join_factor_loss src j hj z hz (ready _ _ hready)).mono (by gcongr) }

/-- A rate-and-gap source tail supplies an event stable under larger constants and
inclusion of its extra comparisons and the sample's baseline. The baseline can include
other allowed comparisons. Source: `04-calculus.tex:59–77,115–122,407–429`. -/
theorem numericalSourceLosses_event {B : DifferentiatedPacketBounds T E}
    (source : NumericalSourceLossesOn E B) (ε : ℝ) (positive : 0 < ε) :
    ∃ (K : ℝ) (H : RateThreshold m), CommonFar T H ∧
      ∀ c G, K ≤ c → (∀ v ∈ H.comparisons, v ∈ G.comparisons) →
        0 ≤ c ∧ ((∀ v ∈ B.threshold.comparisons, v ∈ G.comparisons) →
          NumericalSourceLossBounds T E B.toUniformPacketBounds B.fixedSourceLossData ε c G) := by
  obtain ⟨K, H, nonnegative, far, loss⟩ := source ε positive
  refine ⟨K, H, far, fun c G larger extra => ⟨nonnegative.trans larger, fun baseline => ?_⟩⟩
  exact numericalSourceLoss_weaken loss larger (fun v mem =>
    (List.mem_append.mp mem).elim (baseline v) (extra v))

#print axioms numericalSourceLoss_weaken
#print axioms numericalSourceLosses_event

end Hilbert16.CleanRoom
