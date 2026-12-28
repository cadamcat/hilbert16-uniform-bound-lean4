import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProjectionDeriv
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProjectionDrift
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePushFacts
/-!
# Pushing tests, families and evaluations of the passive extension

A test of a working request is pushed to a test of its old request by
projecting its ordinary test; controlled families keep every constant (the
projected coordinates are old coordinates of the test). An evaluation of a
pulled lifted function along a test is an evaluation of the old function along
the pushed test, reading the jets of the lifted words.
Source: 04-calculus.tex:46–77,90–109,1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}

/-- The projection of an extended ordinary test. -/
def passivePushOrdinary {b : Space n} {r : Space q} {N : ℕ}
    (O : OrdinaryTest (n + q) (Fin.append b r) N) : OrdinaryTest n b N where
  domain := O.domain
  domain_open := O.domain_open
  value z := passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value z)
  holomorphic := ((passivePushFacts n q k).1 b r N O).1
  real_symmetric := ((passivePushFacts n q k).1 b r N O).2.1
  start := O.start
  halfWidth := O.halfWidth
  halfWidth_positive := O.halfWidth_positive
  forward_domain := O.forward_domain
  real_reference u := passiveOrdinaryProjection (𝕜 := ℝ) n q (O.real_reference u)
  real_agreement := ((passivePushFacts n q k).1 b r N O).2.2.1
  return_to_germ := ((passivePushFacts n q k).1 b r N O).2.2.2
  slow_jets j a := O.slow_jets (Fin.castAdd q j) a

/-- Push a test of a working request to its old request. -/
def passivePushTest {b : Space n} {r : Space q} {R : PacketRequest m (n + q) k (Fin.append b r)}
    {W : PacketRequest m n k b} (T : PacketTest F (n + q) (Fin.append b r)
      (passiveWorkingRequest r R W)) : PacketTest F n b W where
  path := T.path
  ordinary := passivePushOrdinary (k := k) T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range sign j z hz hcut :=
    ⟨(T.full_ordinary_range sign j z hz hcut).1, (T.full_ordinary_range sign j z hz hcut).2.2.1⟩
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

theorem passivePushTest_input {b : Space n} {r : Space q}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    (T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)) (z : ℂ) :
    passiveInputProjection (𝕜 := ℂ) n q k (T.input z) = (passivePushTest T).input z :=
  (passivePushFacts n q k).2.2.1 _ _

/-- Push a controlled family of a working request to its old request. -/
def passivePushControlled {b : Space n} {r : Space q}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι) :
    ControlledPacketTests F b W ι where
  test i := passivePushTest (A.test i)
  ordinary_forward_strip := A.ordinary_forward_strip
  ordinary_room_width := A.ordinary_room_width
  anchorFloor := A.anchorFloor
  anchor_floor := A.anchor_floor
  startFloor := A.startFloor
  start_floor := A.start_floor
  polylogBound := A.polylogBound
  polylog_bound := A.polylog_bound
  bufferBound := A.bufferBound
  buffer_bound := A.buffer_bound
  free_rules := A.free_rules
  cap_control := A.cap_control
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := A.comparisons_diverge
  ordinary_jet_bound i j a := A.ordinary_jet_bound i (Fin.castAdd q j) a
  positive_jet_small L i j a := A.positive_jet_small L i (Fin.castAdd q j) a
  backgroundControl := A.backgroundControl
  background_domain := A.background_domain
  background_value := A.background_value
  background_reference := A.background_reference
  background_bound := A.background_bound
  geometry_bound := A.geometry_bound
  geometry_error := A.geometry_error
  geometry_error_bound := A.geometry_error_bound
  individual_return U hU hb i :=
    A.individual_return _ ((passivePushFacts n q k).2.1 b r U hU hb).1
      ((passivePushFacts n q k).2.1 b r U hU hb).2 i
  ordinary_room_growth :=
    OrdinaryRoomGrowth.of_deriv_le A.ordinary_room_growth (fun i => passivePushTest (A.test i))
      A.threshold id A.bufferBound A.buffer_bound 1 0 zero_le_one le_rfl
      (fun _ _ _ _ hz _ => hz) (fun _ _ _ _ _ h => h)
      (fun i sign j z hz _ _ => by
        rw [one_mul, add_zero]
        exact passiveOrdinaryProjection_deriv_le (A.test i).ordinary z
          ((A.test i).room_ordinary_range hz).1)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ => le_rfl)
  ordinary_room_drift :=
    OrdinaryRoomDrift.of_le A.ordinary_room_drift (fun i => passivePushTest (A.test i)) id 1
      zero_le_one (fun _ _ _ _ hz _ => hz)
      (fun i _ _ z _ _ => (passiveOrdinaryProjection_drift_le ((A.test i).ordinary.value z)
        ((A.test i).ordinary.real_reference z.re)).trans (one_mul _).symm.le)
      (fun _ => le_rfl)
  ordinary_derivative_taylor := A.ordinary_derivative_taylor.coordinates
    (fun _ _ _ => Set.Subset.rfl) le_rfl (by
      intro i j
      refine Or.inl ⟨j.castAdd q, ?_, ?_⟩
      · funext z
        simp [passivePushTest, passivePushOrdinary, passiveOrdinaryProjection, coordinateSelector_apply]
      · funext u
        simp [passivePushTest, passivePushOrdinary, passiveOrdinaryProjection, coordinateSelector_apply])

/-- An evaluation of a pulled function gives an evaluation of the old function
along the projected inputs. -/
def passivePushLifted {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input : ℂ → ComplexSpace (n + k)} {input' : ℂ → ComplexSpace ((n + q) + k)}
    (hinput : ∀ z, passiveInputProjection (𝕜 := ℂ) n q k (input' z) = input z)
    (V : LiftedEvaluation (passivePull n q k g) D input') : LiftedEvaluation g D input where
  lift := V.lift
  jet word := V.jet (passiveLiftWord n q k word)
  locally_represented := (passivePushFacts n q k).2.2.2.1 g D input input' hinput V

/-- The retained determinations of a seed of the extended core, carried to the
old core along the pushed test. -/
def passivePushFlagEvaluation {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    (E : PacketFlagEvaluation (passiveCore P q r) T) :
    PacketFlagEvaluation P.core (passivePushTest T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := passivePushLifted (passivePushTest_input T) (E.background sign j l)
  logarithm sign j l := passivePushLifted (passivePushTest_input T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff c := passivePushLifted (passivePushTest_input T) (E.cutoff c)

/-- An evaluation of the extended core along a test of a working request is an
evaluation of the old core along the pushed test. -/
def passivePushEvaluation {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {W : PacketRequest m n k b}
    {T : PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W)}
    (E : PacketEvaluation (passiveCore P q r) T) :
    PacketEvaluation P.core (passivePushTest T) where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α := passivePushLifted (passivePushTest_input T) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background sign j l := passivePushLifted (passivePushTest_input T) (E.background sign j l)
  logarithm sign j l := passivePushLifted (passivePushTest_input T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    passivePushLifted (passivePushTest_input T) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value l sign j word z hz :=
    E.background_zero_value l sign j (passiveLiftWord n q k word) z hz
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff c := passivePushLifted (passivePushTest_input T) (E.cutoff c)

end Hilbert16.OrdinaryPacketPackages
