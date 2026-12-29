import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
/-! # Retention of the old width charges on the independent chart -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCalibratedInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

private theorem extended {l m n : ℕ} (a : Fin l ↪o Fin m) (b : Fin l ↪o Fin n)
    (count : m = n) (keep : ∀ i, (b i).val = (a i).val) (γ : Space l) :
    HEq (extendScaleCoefficient a γ) (extendScaleCoefficient b γ) := by
  subst n
  have eq : b = a := by
    apply RelEmbedding.ext
    exact fun i => Fin.ext (keep i)
  subst b
  rfl

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (A₀ : ScheduledCalibratedInput D w ν r)

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
