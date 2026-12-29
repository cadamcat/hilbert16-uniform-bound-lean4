import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
/-! # Local identities on a compared product -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {β : Space E.m} {order target loss : ℕ}
  {f f' g g' : Space (E.n + E.k) → ℝ}

theorem sends_self (E : ScheduledPreparedEndpoint source) : E.SendsBalls E id id :=
  fun ε pos => ⟨ε, pos, Eventually.of_forall fun _ _ h => h⟩

theorem Compares.congr (close : E.Compares β order target f g) (uncut : E.NoCut)
    (strict : 0 < exponentOfCoordinates E.m β)
    (same : ∀ᶠ x in E.sourceFilter, f =ᶠ[𝓝 x] f' ∧ g =ᶠ[𝓝 x] g') :
    E.Compares β order target f' g' :=
  ScheduledPreparedChain.transfer_comparison (H := E.chain) (J := E.chain)
    E.sends_self strictMono_id uncut strict (Eventually.of_forall fun _ => rfl) same close

theorem Grows.congr (bound : E.Grows β order loss g) (uncut : E.NoCut)
    (strict : 0 < exponentOfCoordinates E.m β)
    (same : ∀ᶠ x in E.sourceFilter, g =ᶠ[𝓝 x] g') :
    E.Grows β order loss g' :=
  ScheduledPreparedChain.transfer_growth (H := E.chain) (J := E.chain)
    E.sends_self strictMono_id uncut strict (Eventually.of_forall fun _ => rfl) same bound

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
