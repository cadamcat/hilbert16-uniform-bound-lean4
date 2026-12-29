import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
/-! # A single ordinary ball serving the inputs at all earlier positions -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source}

theorem sourceBall_mono {r t : ℝ} (le : r ≤ t) (a : ℕ) :
    E.sourceBall r a ⊆ E.sourceBall t a :=
  fun _ h => ⟨ball_subset_ball le h.1, h.2⟩

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
