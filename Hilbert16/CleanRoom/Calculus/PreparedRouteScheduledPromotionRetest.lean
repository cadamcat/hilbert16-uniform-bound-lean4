import Hilbert16.CleanRoom.Calculus.PreparedRouteNestedRootClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedGraphRetest
/-! # The single new degree in a retested promotion -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers Hilbert16.Retest
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The relative flag and the observed transverse samples have a common
clock. The extra independent coordinate is retained at the retested
endpoint before the transverse equation is imposed.
Source: `05-elimination.tex:103–155,233–269,725–729`. -/
structure ScheduledPromotionReplay (E : ScheduledPreparedEndpoint source)
    {r : ℕ} (O : OrdinaryFlag E.F r) (w : ℕ → ℝ) where
  extension : FlagSaturation O
  free : Fin E.k ↪o Fin extension.freeCount
  eligible : FloorPlan.eligible extension free
  exponent : Space extension.scaleCount
  constant : ℝ
  remainder : Space extension.ordinaryCount
  residual : PreparedResidualChain extension exponent constant remainder
  strict_order : 0 < exponentOfCoordinates extension.scaleCount exponent
  sign : Bool
  clock : ℕ → ℕ
  strict : StrictMono clock
  signed : ∀ a, w (clock a) = lateralSign sign * Real.exp
    (-(∑ j, exponent j * extension.flag.sequence.scale a j) -
      (constant + ∑ j, remainder j * extension.flag.ordinary a j))
  result : ScheduledPreparedEndpoint source
  paired : ScheduledPreparedRetention E result
  selected : ℕ → ℕ
  grows : StrictMono selected
  graph : result.GraphRecipe
  fixed : E.chain.FixedFreeAlong clock → result.chain.FixedFreeAlong id
  history : paired.Chronological (clock ∘ selected) (fun _ _ h => h.LeadingComparison)
  samples : paired.ExactSamples (clock ∘ selected)
  nodes : HEq paired.node extension.oldNode
  frees : HEq paired.free free
  scale_count : result.m = extension.scaleCount
  free_count : result.k = extension.freeCount
  signature : HEq result.F extension.signature
  size : result.n = extension.ordinaryCount - r + E.n
  balance : result.n + result.k = E.n + E.k + 1
  addedOrdinary : ∀ a (i : Fin result.n) (j : Fin extension.ordinaryCount), i.val = j.val →
    i.val < extension.ordinaryCount - r →
      result.anchors.point a (Fin.castAdd result.k i) = extension.flag.ordinary (selected a) j
  addedFree : ∀ a (i : Fin result.k) (j : Fin extension.freeCount), i.val = j.val → i ∉ range paired.free →
    result.anchors.point a (Fin.natAdd result.n i) =
      extension.flag.sequence.scale (selected a) (extension.signature.freeNode j)

namespace ScheduledPromotionReplay

variable {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  (R : ScheduledPromotionReplay E O w)

/-- There is precisely one new input, ordinary or free. -/
theorem degree :
    (R.result.n = E.n + 1 ∧ R.result.k = E.k) ∨ (R.result.n = E.n ∧ R.result.k = E.k + 1) := by
  have ordinary : E.n ≤ R.result.n := by
    simpa using Fintype.card_le_of_injective R.paired.ordinary R.paired.ordinary.injective
  have free : E.k ≤ R.result.k := by
    simpa using Fintype.card_le_of_injective R.paired.free R.paired.free.injective
  have balance := R.balance
  omega

theorem through (hit : E.chain.Through) : R.result.chain.Through :=
  R.samples.through hit

end ScheduledPromotionReplay

variable {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)

section Initial

variable {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag F l c}
  {B : PacketRegimeWitness (Y 0).core}

end Initial

section Nested

variable {S : FlagSaturation (packetOrdinaryFlag P.core A)}
  {u₀ : Fin k ↪o Fin S.freeCount} {C₀ : RealFlagCoordinates F n b}
  {flag : T = FlagLift F} {e : Joint.Presented T C₀}
  (old : Joint.PreparedTested (P := P) (A := A) flag e S u₀)
  (oldEligible : FloorPlan.eligible S u₀)
  (prior : ScheduledPreparedRecorded old.field.core (fun _ : Fin 1 => old.field.core))
  {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag S.signature l c}
  {B : PacketRegimeWitness (Y 0).core}

end Nested

end Hilbert16.CleanRoom.Route
