import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibrationCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
/-! # Tracking an earlier center through the completed replay -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift

namespace Mark

variable {D : ScheduledPreparedEndpoint source} (M : Mark V D)

variable {j : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (j.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput j.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D j X ν r s order target) (Z : L.result.Correction)

/-- The corrected chart has the very earlier occurrence, with
its input read through the completed map. The negative exponents
after that occurrence are bounded at the current width.
Source: `05-elimination.tex:233–269,387–400,436–461,649–673`. -/
def corrected : Mark V Z.result :=
  ⟨_, L.corrected_position Z M.position M.member, M.paired, M.readings, M.transverse, M.solved, M.passive, M.history⟩

end Mark

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
