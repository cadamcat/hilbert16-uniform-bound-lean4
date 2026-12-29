import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
/-! # A uniform left slack of the common far thresholds

The common far thresholds compare the logarithms, the speeds and their gaps on the free paths. Before the cut of a
controlled family the caps of its free paths may still be off, and then no level at a column reads a gap a fixed step
before it. Once one common far threshold holding the gaps of the caps is ready after the common starts, the caps are on,
and every common far threshold is read a fixed step before every column past the working anchors, for every step below
the backstep, with one more common far threshold. From one family to a second one on the same free paths whose
backgrounds are bounded as those of the first, every common far threshold is read at the same time. Both hold for a
signature with the block shape, which every saturated sequence over it gives.
Source: `02-flags.tex:305–336`; `04-calculus.tex:34–77,223–241,663–713`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ}

/-- For a signature with the block shape, one common far threshold, holding the gaps of the caps, gives a left slack to
every controlled family with tuned free paths on which it is ready after the common starts: every common far threshold
is ready a step before the columns past the working anchors where one more common far threshold is ready, for every
positive step below the backstep.
Source: `02-flags.tex:17–71,305–336`; `04-calculus.tex:34–77,223–241,663–713`. -/
def UniformLeftSlack (F : FlagSignature m k) (b : Space n) : Prop :=
  LeftSlack.BlockShape F → ∃ G₀ : RateThreshold m, (∀ e ∈ G₀.comparisons, RateGapExpression e.1) ∧
    ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
      (∀ i, TunedFreeRules (A.test i).path) →
      (∀ i u, (A.test i).geometry.commonStart < u → G₀.Ready (A.test i).path u) →
      ∀ far : RateThreshold m, CommonFar A far → ∀ c : ℝ, 0 < c → c < R.backstep →
        ∃ H : RateThreshold m, CommonFar A H ∧
          ∀ i u, (A.test i).workingAnchor ≤ u → H.Ready (A.test i).path u → far.Ready (A.test i).path (u - c)

/-- The uniform left slack holds for every signature, with the threshold of consecutive gaps at least one. -/
theorem uniformLeftSlack (F : FlagSignature m k) (b : Space n) : UniformLeftSlack F b :=
  fun shape => ⟨LeftSlack.consecutiveFloor m, LeftSlack.consecutiveFloor_rateGap,
    fun A _ floor far common c cpos short =>
      LeftSlack.far_ready_before short (LeftSlack.back_consecutive shape cpos.le short floor) far common⟩

end Hilbert16.CleanRoom
