import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargeJoin
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnitStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The old and new denominator estimates at a corrected replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable (Z : R.result.Correction)


open private ScheduledRatioGraph.raised_same from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCharge

theorem node_count : R.result.m = D.m := by
  have count := R.result.chain.initial_signature
  rw [R.initial] at count
  exact count.1.symm.trans D.chain.initial_signature.1

theorem corrected_power (β : Space D.m) (a : ℕ) :
    monomialValue Z.result.field (extendScaleCoefficient R.complete.oldNode β) (Z.result.anchors.point a) =
      monomialValue D.field β (R.complete.map (Z.result.anchors.point a)) :=
  scheduled_monomial_map (D := D) (E := R.result) R.complete β _ (Z.result.anchors.admissible a)

set_option maxHeartbeats 1000000 in
/-- The older charges are transported by the composed physical
map, with no bound in terms of the replay width required. Only
the new negative powers are estimated at that width.
Source: `05-elimination.tex:264–281,436–461,495–526,799–816`. -/
theorem join_charges {start : ℕ} {β : Space D.m} (paid : ChargedSince D start β)
    {ρ : ℕ → ℝ} {a b : ℕ}
    (left : ∀ᶠ j in atTop, ρ j ^ a ≤ monomialValue D.field β (R.complete.map (Z.result.anchors.point j)))
    (right : ∀ᶠ j in atTop, ρ j ^ b ≤ monomialValue R.result.field R.pair.width (Z.result.anchors.point j)) :
    ∃ (γ : Space Z.result.m) (K : ℕ), ChargedSince Z.result start γ ∧
      ∀ᶠ j in atTop, ρ j ^ K ≤ monomialValue Z.result.field γ (Z.result.anchors.point j) := by
  have eq := ScheduledRatioGraph.raised_same R.complete.oldNode R.node_count R.node β
  have old := paid.change eq
  have new := R.corrected_charge Z (ChargedSince.at_end (D := D) (exponentCoordinates D.m ν))
  have nonneg : 0 ≤ exponentOfCoordinates Z.result.m R.pair.width := R.pair.positive.le
  refine @ChargedSince.join _ T m n k F _ P A source D Z.result start
    (extendScaleCoefficient R.complete.oldNode β) R.pair.width ρ a b
    ?_ (Z.uncut R.pair.uncut) old new nonneg ?_ right
  · intro j hj
    exact ⟨_, R.corrected_position Z j hj, rfl, rfl⟩
  · exact left.mono fun a h => h.trans_eq (R.corrected_power Z β a).symm

#print axioms node_count
#print axioms corrected_power
#print axioms join_charges

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
