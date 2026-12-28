import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSubRooms
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Differentiated
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.ResponseFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveResponseCommonStart
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveResponseFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveResponseGrowth
/-!
# Planned responses of the passive extension

The lifted old response (`passiveResponse`): its family is the passive family
lift of the old response family by mixed ordinary tests, its evaluations the
lifted old evaluations, its bounds the lifted old differentiated bounds
(the same constants and truncations), and every geometric and threshold
field is the old response's.
Source: 03-separation.tex:78–105; 04-calculus.tex:46–77,93–96,108–122,
1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
  {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
  {W : PacketRequest m n k b} {R : PacketRequest m (n + q) k (Fin.append b r)}

/-- The passive family lift of an old response family by the mixed ordinary
tests of a new family. -/
def passiveResponseLift (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι)
    (E : ∀ i, PacketFlagEvaluation (passiveCore P q r) (A.test i))
    (O : FlagPacketResponse (passivePushControlled A) (fun i => passivePushFlagEvaluation (E i))) :
    PassiveFamilyLift r O.family R where
  lift i :=
    { ordinary := passiveMixedOrdinary (A.test i).ordinary (O.family.test i).ordinary
      anchor := max (A.test i).workingAnchor (O.family.test i).workingAnchor
      anchor_eq := passiveResponse_anchor_eq A E O i
      range := (passiveResponseFacts hW A E O).range i
      start_le := (passiveResponseFacts hW A E O).start_le i
      value_eq := (passiveResponseFacts hW A E O).value_eq i }
  bound := max O.family.commonBound A.commonBound
  bound_ge := le_max_left _ _
  modulus := fun L => passiveSumModulus (O.family.smallJets L) (A.smallJets L)
  modulus_ge L u := le_add_of_nonneg_right ((A.smallJets L).nonnegative u)
  jet_bound i j a ha u hu hf := by
    have le := (le_max_left (A.test i).workingAnchor (O.family.test i).workingAnchor).trans_eq
      (passiveResponse_anchor_eq A E O i).symm
    exact (A.ordinary_jet_bound i j a ha u hu.1 ((sub_le_sub_right le W.backstep).trans hf)).trans
      (le_max_right _ _)
  jet_small L i j a h0 ha u hu hf hw := by
    have le := (le_max_left (A.test i).workingAnchor (O.family.test i).workingAnchor).trans_eq
      (passiveResponse_anchor_eq A E O i).symm
    have clock : (A.test i).path.anchor = (O.family.test i).path.anchor := (O.same_inputs i).2.2.2.2.1
    exact (A.positive_jet_small L i j a h0 ha u hu.1
      ((sub_le_sub_right le W.backstep).trans hf) (by rwa [clock])).trans
      (le_add_of_nonneg_left ((O.family.smallJets L).nonnegative u))
  returns U hU hb i := A.individual_return U hU hb i
  words_le := (passiveResponseFacts hW A E O).words_le
  forward_strip i z hz hw :=
    ⟨A.ordinary_forward_strip i z ((flagPacketResponse_commonStart_le O i).trans_lt hz)
        (by rw [← (A.test i).geometry_backstep]; exact ((flagPacketResponse_commonStart_le O i).trans_lt hz).le)
        (hw.trans_le (min_le_left _ _)),
      O.family.ordinary_forward_strip i z hz ((O.family.test i).geometry_backstep.ge.trans hz.le)
        (hw.trans_le (min_le_right _ _))⟩
  room_width i sign j z hz :=
    lt_min (A.ordinary_room_width i sign j z (O.domain_subset i sign j hz))
      (O.family.ordinary_room_width i sign j z hz)
  growth := passiveResponseLift_growth hW A E O
  drift := OrdinaryRoomDrift.of_sub_rooms A.ordinary_room_drift _ id (fun _ => rfl) (fun _ => rfl)
    (fun i sign j z hz => O.domain_subset i sign j hz)
    (fun i => sub_le_sub_right (le_max_left _ _) W.backstep)
  ordinaryTaylor := A.ordinary_derivative_taylor.restrict id
    (fun _ => rfl) (fun _ => rfl) O.domain_subset le_rfl

/-- The lifted old response. -/
def passiveResponse (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι)
    (E : ∀ i, PacketFlagEvaluation (passiveCore P q r) (A.test i))
    (O : FlagPacketResponse (passivePushControlled A) (fun i => passivePushFlagEvaluation (E i))) :
    FlagPacketResponse A E where
  family := (passiveResponseLift hW A E O).family
  evaluation := (passiveResponseLift hW A E O).evaluation O.evaluation
  bounds := passiveLiftDifferentiatedBounds (passiveResponseLift hW A E O) O.evaluation O.bounds
  same_inputs i := ⟨(O.same_inputs i).1, (O.same_inputs i).2.1, (O.same_inputs i).2.2.1,
    (O.same_inputs i).2.2.2.1, (O.same_inputs i).2.2.2.2.1, rfl⟩
  domain_subset := O.domain_subset
  side_weight := O.side_weight
  side_power := O.side_power
  epsilon := O.epsilon
  contours := O.contours
  side_defining := O.side_defining
  cutoff_overlap := (passiveResponseFacts hW A E O).cutoff_overlap
  threshold := O.threshold
  threshold_expressions := O.threshold_expressions
  seed_coverage := fun i z hz => O.seed_coverage i z hz
  retained_threshold_expressions := O.retained_threshold_expressions
  family_threshold_expressions := O.family_threshold_expressions
  family_ready := O.family_ready
  family_logarithm := O.family_logarithm
  full_forward_ray := O.full_forward_ray
  lifts := O.lifts

/-- The numerical and geometric metadata shared with the same parent response.
Source: 03-separation.tex:174–204; 04-calculus.tex:46–77,1089–1144. -/
def PassiveResponseMetadata {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι)
    (E : ∀ i, PacketFlagEvaluation (passiveCore P q r) (A.test i))
    (O : FlagPacketResponse (passivePushControlled A) (fun i => passivePushFlagEvaluation (E i)))
    (resp : FlagPacketResponse A E) : Prop :=
  resp.bounds.sourcePrecision = O.bounds.sourcePrecision ∧
  resp.bounds.joinPrecision = O.bounds.joinPrecision ∧
  resp.bounds.joinWeight = O.bounds.joinWeight ∧
  resp.bounds.joinReserve = O.bounds.joinReserve ∧
  (∀ i, (resp.family.test i).geometry.constant = (O.family.test i).geometry.constant) ∧
  (∀ i sign band, ((resp.family.test i).geometry.room sign band).start =
    ((O.family.test i).geometry.room sign band).start) ∧
  (∀ i sign band u, ((resp.family.test i).geometry.room sign band).collarWidth u =
    ((O.family.test i).geometry.room sign band).collarWidth u)

/-- The passive lift retains its parent's common source and join metadata,
geometry constants, room starts and every collar on the same response.
Source: 03-separation.tex:174–204; 04-calculus.tex:46–77,1089–1144. -/
theorem passiveResponse_metadata (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι)
    (E : ∀ i, PacketFlagEvaluation (passiveCore P q r) (A.test i))
    (O : FlagPacketResponse (passivePushControlled A) (fun i => passivePushFlagEvaluation (E i))) :
    PassiveResponseMetadata A E O (passiveResponse hW A E O) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end Hilbert16.OrdinaryPacketPackages
