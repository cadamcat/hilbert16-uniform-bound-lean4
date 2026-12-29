import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeed
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
/-! # The polynomial reply with compatible retained cutoffs -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {ι : Type}

/-- Agreement of the selected cutoff jets on the overlap with a supplied
seed. Source: 04-calculus.tex:95–100,115–118. -/
def CutoffSeedAgreement {K : PacketCore Tag F n b} {U V : PacketRequest m n k b}
    {T : PacketTest F n b U} {S : PacketTest F n b V}
    (E : PacketEvaluation K T) (seed : PacketFlagEvaluation K S) : Prop :=
  ∀ c word z, z ∈ E.cutoffDomain c → z ∈ seed.cutoffDomain c →
    (E.cutoff c).jet word z = (seed.cutoff c).jet word z

end Hilbert16.CleanRoom.JointGrowth
