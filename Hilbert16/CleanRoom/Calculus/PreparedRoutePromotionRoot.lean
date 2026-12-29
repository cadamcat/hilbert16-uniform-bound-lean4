import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.CleanRoom.Calculus.PreparedRouteSignedFloor
/-! # A signed promotion at the selected original indices -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The sign and the eligible saturated flag of a numerical promotion on
the selected original indices. The height sequence and the bounded
remainder are kept on its exact clock.
Source: `05-elimination.tex:103–155,233–239,725–729`. -/
structure PreparedRootPromotion (index : ℕ → ℕ) (v : ℕ → ℝ) where
  extension : FlagSaturation (packetOrdinaryFlag P.core A)
  free : Fin k ↪o Fin extension.freeCount
  eligible : FloorPlan.eligible extension free
  sign : Bool
  clock : ℕ → ℕ
  strict : StrictMono clock
  original_indices : extension.subsequence = index ∘ clock
  exponent : Space extension.scaleCount
  exponent_pos : 0 < exponentOfCoordinates extension.scaleCount exponent
  constant : ℝ
  remainder : Space extension.ordinaryCount
  signed : ∀ a,
    v (clock a) = lateralSign sign *
      Real.exp (-(∑ j, exponent j * extension.flag.sequence.scale a j) -
        (constant + ∑ j, remainder j * extension.flag.ordinary a j))

end Hilbert16.CleanRoom.Route
