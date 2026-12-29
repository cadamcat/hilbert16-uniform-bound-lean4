import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
/-! # Following the single center equation through a retest -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

def singleEquation {d : ℕ} (instruction : Instruction) (i : Fin (d+1)) : Prop :=
  ∃ (l : ℕ) (c : Space l) (u : Space 1), instruction = .solve c u (fun _ => i)

/-- The single equation at a selected position remains the same
named equation after a simultaneous enlargement of the product.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,710–748`. -/
theorem singleEquation.retained {p : ScheduledPreparedRetention D E}
    {a b : Instruction} {i : Fin (D.d + 1)}
    (one : singleEquation a i) (pair : p.step a b) :
    singleEquation b (p.slot i) := by
  obtain ⟨l, c, u, rfl⟩ := one
  rcases pair with ⟨_, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ |
    ⟨_, _, _, _, eq, _⟩ | ⟨n, N, q, y, z, v, idx, _, _, eq, rfl, _⟩ |
    ⟨_, _, _, _, eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩
  all_goals try contradiction
  cases eq
  exact ⟨_, _, _, rfl⟩

end Hilbert16.CleanRoom.Route
