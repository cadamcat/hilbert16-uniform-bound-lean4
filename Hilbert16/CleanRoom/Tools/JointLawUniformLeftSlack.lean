import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
/-! # A uniform left slack of the common far thresholds

The common far thresholds compare the logarithms, the speeds and their gaps on the free paths. Before the cut of a
controlled family the caps of its free paths may still be off, and then no level at a column reads a gap a fixed step
before it. Once one common far threshold holding the gaps of the caps is ready after the common starts, the caps are on,
and every common far threshold is read a fixed step before every column past the working anchors, for every step below
the backstep, with one more common far threshold. From one family to a second one on the same free paths whose
backgrounds are bounded as those of the first, every common far threshold is read at the same time. Both hold for a
signature with the block shape, which every saturated sequence over it gives.
Source: `02-flags.tex:305–336`; `04-calculus.tex:34–77,223–241,663–713`. -/

set_option autoImplicit false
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

/-- For a signature with the block shape: two families on the same free paths, both with backgrounds bounded by one
constant after their common starts: every common far threshold of rates and gaps is ready on the second family at the
times after both common starts where one more is ready on the first. The free logarithms are the same on both paths and
the dependent ones are the same exponential sums of the later ones up to the backgrounds, so the nodes are compared one
by one.
Source: `02-flags.tex:17–71,288–336,389–404`; `04-calculus.tex:34–77,223–241,663–713`. -/
def TwoPathLeftSlack (F : FlagSignature m k) : Prop :=
  LeftSlack.BlockShape F →
    ∀ {n n' : ℕ} {b : Space n} {b' : Space n'} {R : PacketRequest m n k b} {R' : PacketRequest m n' k b'} {ι : Type}
      (A : ControlledPacketTests F b R ι) (A' : ControlledPacketTests F b' R' ι),
      (∀ i, (A'.test i).path.freeLog = (A.test i).path.freeLog) →
      ∀ M : ℝ, (∀ i u j, (A.test i).geometry.commonStart < u → |(A.test i).path.referenceBackground u j| ≤ M) →
        (∀ i u j, (A'.test i).geometry.commonStart < u → |(A'.test i).path.referenceBackground u j| ≤ M) →
        ∀ far : RateThreshold m, (∀ e ∈ far.comparisons, RateGapExpression e.1) →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
            ∀ i u, (A.test i).geometry.commonStart < u → (A'.test i).geometry.commonStart < u →
              H.Ready (A.test i).path u → far.Ready (A'.test i).path u

/-- The two-path left slack holds for every signature. -/
theorem twoPathLeftSlack (F : FlagSignature m k) : TwoPathLeftSlack F :=
  fun shape _ _ _ _ _ _ _ A A' same _ bgA bgA' far rates =>
    LeftSlack.far_reads (A := A) (A' := A') shape same bgA bgA' far rates

#print axioms UniformLeftSlack
#print axioms TwoPathLeftSlack
#print axioms uniformLeftSlack
#print axioms twoPathLeftSlack

end Hilbert16.CleanRoom
