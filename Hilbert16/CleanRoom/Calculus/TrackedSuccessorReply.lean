import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
/-! # Exact tracked successors with their analytic estimates

A tracked successor is evaluated at the chosen later answer. The source
losses and the readiness of the resulting bounds are kept with the
successor, and its own anchor clock keeps the original allowance.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {R : PacketRequest m n k b} {growth : PacketRequest m n k b → ℝ}

/-- Estimates attached to the exact evaluation of one selected reply. -/
def SelectedReplyEstimates {plan : ∀ Q : PacketRequest m n k b, PlannedPacketRequest C Q}
    {availability : PacketAvailability C plan} {rate : ℝ} (S : SelectedHistoryFamily availability rate R) : Prop :=
  NumericalSourceLossesOn S.evaluation S.bounds ∧
    ∃ far : RateThreshold m, CommonFar S.family far ∧
      ∀ q z, ForwardTarget S.family far q z → S.bounds.threshold.Ready (S.family.test q).path z.re

/-- The bounds of the selected reply have a rate-only view with the same
source data, evaluations and growth prices. -/
def SelectedRateEstimates {plan : ∀ Q : PacketRequest m n k b, PlannedPacketRequest C Q}
    {availability : PacketAvailability C plan} {rate : ℝ} (S : SelectedHistoryFamily availability rate R)
    (growth : PacketRequest m n k b → ℝ) : Prop :=
  ∃ B : DifferentiatedPacketBounds (RateFamily.rateFamily S.family) S.evaluation,
    S.bounds = RateFamily.bounds B ∧
    ∀ L, L.Refines R → PacketLabelGrowth (RateFamily.rateFamily S.family) S.evaluation L (growth L)

namespace OwnAnswers

variable {P : OwnAnswers V growth} {S : RoomService V near} {regime : PacketRegimeWitness C₀} {within : P.FirstRoomsIn S}

open private clock_diverges from Hilbert16.CleanRoom.Tools.JointLawChartRebase

end OwnAnswers

end Hilbert16.CleanRoom.JointGrowth
