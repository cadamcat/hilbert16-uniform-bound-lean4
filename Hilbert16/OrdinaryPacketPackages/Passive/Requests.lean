import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Center.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.MonotoneRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWorkingRoomFacts
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-!
# Finite requests under a passive ordinary extension

Every control of a finite request except its derivative words and ordinary
room is independent of the number of ordinary inputs. A new request is pushed
to the old germ with the passive-free words and the pushed room. A new request
is planned through the plan of its push; its working request keeps every old
working control, requests the old working words and its own words, and uses
the working room cut from both rooms.
Source: 03-separation.tex:91–105 (finite requests, constants fixed by the
request); 04-calculus.tex:34–77,1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

variable {m n q k : ℕ}

/-- A request at another number of ordinary inputs with the same
dimension-free controls, new words and a new room; it has no ordinary domain requirements
(they live in the other ordinary space). -/
def requestWithWordsRoom {N N' : ℕ} {b : Space N} {b' : Space N'} (R : PacketRequest m N k b)
    (D : Finset (List (ComplexDerivativeSlot (N' + k)))) (hD : SublistClosed D)
    (O : OrdinaryRoom N' b') : PacketRequest m N' k b' where
  labels := R.labels
  retainedJoins := R.retainedJoins
  domainUses := R.domainUses
  minimumSideWeight := R.minimumSideWeight
  minimumSideWeight_positive := R.minimumSideWeight_positive
  maximumJoinEpsilon := R.maximumJoinEpsilon
  maximumJoinEpsilon_positive := R.maximumJoinEpsilon_positive
  derivatives := D
  derivatives_sublist := hD
  transitions := R.transitions
  normalizations := R.normalizations
  jetOrder := R.jetOrder
  taylorOrder := R.taylorOrder
  backstep := R.backstep
  backstep_positive := R.backstep_positive
  angularBufferPowers := R.angularBufferPowers
  safeIntervalLength := R.safeIntervalLength
  safeIntervalLength_positive := R.safeIntervalLength_positive
  collarWindowConstant := R.collarWindowConstant
  collarWindowConstant_positive := R.collarWindowConstant_positive
  ordinary := O

/-- The monotone planning room of a new request. Its two fixed sets depend
only on the original smaller set; the positive buffer is selected afterward.
The original auxiliary tube controls the unchanged passive fiber radius.
Source: 04-calculus.tex:34–77,1089–1144. -/
def passivePushRoom {b : Space n} (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    OrdinaryRoom n b := passivePlanningRoom r O

/-- The working room cut from a new room and an old room. -/
def passiveWorkingRoom {b : Space n} (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r))
    (W : OrdinaryRoom n b) : OrdinaryRoom (n + q) (Fin.append b r) :=
  roomOfFacts (passiveWorkingSmaller r O W) (passiveWorkingLarger r O W)
    (min W.slack (O.slack / 4)) ((passiveWorkingRoomFacts r O).1 W)

/-- Push a new request to the old germ, taking the ordinary projection of each
ordinary domain requirement. -/
def passivePushRequest {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) : PacketRequest m n k b :=
  { requestWithWordsRoom R (passivePushWords R.derivatives)
    ((passiveWordFacts n q k).2.2.2.1 _ R.derivatives_sublist) (passivePushRoom r R.ordinary) with
    ordinaryDomainRequirements := R.ordinaryDomainRequirements.map ((passiveOrdinaryProjection (𝕜 := ℂ) n q) '' ·) }

/-- The working request keeps the old controls, both derivative lists and
the cut room. It keeps the new ordinary domains and the inverse images of
the old ordinary domains under the passive projection. -/
def passiveWorkingRequest {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b) :
    PacketRequest m (n + q) k (Fin.append b r) :=
  { requestWithWordsRoom W (passivePullWords W.derivatives ∪ R.derivatives)
    ((passiveWordFacts n q k).2.2.2.2.2.2.2.2.2.2 _ _
      ((passiveWordFacts n q k).2.2.2.2.1 _ W.derivatives_sublist) R.derivatives_sublist)
    (passiveWorkingRoom r R.ordinary W.ordinary) with
    ordinaryDomainRequirements := R.ordinaryDomainRequirements ++
      W.ordinaryDomainRequirements.map (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' ·) }

private theorem passive_projection_image_preimage (r : Space q) (V : Set (ComplexSpace n)) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q ''
      (passiveOrdinaryProjection (𝕜 := ℂ) n q ⁻¹' V) = V := by
  apply image_preimage_eq
  intro t
  refine ⟨passiveInsertC r t, ?_⟩
  funext i
  simp [passiveOrdinaryProjection, passiveInsertC]

/-- Each old requirement is recovered by pushing the working request. -/
theorem passiveWorkingRequest_push_requirement {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    {U : Set (ComplexSpace n)} (hU : U ∈ W.ordinaryDomainRequirements) :
    U ∈ (passivePushRequest r (passiveWorkingRequest r R W)).ordinaryDomainRequirements :=
  List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_map_of_mem hU),
    passive_projection_image_preimage r U⟩

/-- A domain retained in the working request already projects to a requirement
of the source request. -/
theorem passiveWorkingRequest_requirement_project {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (refines : (passivePushRequest r R).Refines W) {U : Set (ComplexSpace (n + q))}
    (hU : U ∈ (passiveWorkingRequest r R W).ordinaryDomainRequirements) :
    passiveOrdinaryProjection (𝕜 := ℂ) n q '' U ∈ W.ordinaryDomainRequirements := by
  rcases refines with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hRequirements⟩
  rcases List.mem_append.mp hU with hU | hU
  · exact hRequirements _ (List.mem_map_of_mem hU)
  · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    rw [passive_projection_image_preimage r]
    exact hV

/-- The old request realizing a later extension of a working request whose old
request is `W`: the push of the extension, the old words as well, and its room
cut by the old room and by a ball of radius `ε` around the old germ, together
with the old and the newly projected ordinary domain requirements. -/
def passiveJoinRequest {b : Space n} (r : Space q) (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r)) (ε : ℝ) (hε : 0 < ε) :
    PacketRequest m n k b :=
  { requestWithWordsRoom R' (W.derivatives ∪ passivePushWords R'.derivatives)
    ((passiveWordFacts n q k).2.2.2.2.2.2.2.2.2.1 _ _ W.derivatives_sublist
      ((passiveWordFacts n q k).2.2.2.1 _ R'.derivatives_sublist))
    (ballRoom (interRoom (passivePushRoom r R'.ordinary) W.ordinary) ε hε) with
    ordinaryDomainRequirements := W.ordinaryDomainRequirements ++
      (passivePushRequest r R').ordinaryDomainRequirements }

/-- Each new domain of the joined source request has a new full
requirement whose ordinary image is exactly that domain. -/
theorem passiveJoinRequest_new_requirement {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (R' : PacketRequest m (n + q) k (Fin.append b r)) (ε : ℝ) (hε : 0 < ε)
    (refines : (passivePushRequest r R).Refines W) {U : Set (ComplexSpace n)}
    (hU : U ∈ (passiveJoinRequest r W R' ε hε).ordinaryDomainRequirements)
    (hNew : U ∉ W.ordinaryDomainRequirements) :
    ∃ V ∈ R'.ordinaryDomainRequirements,
      V ∉ (passiveWorkingRequest r R W).ordinaryDomainRequirements ∧
        passiveOrdinaryProjection (𝕜 := ℂ) n q '' V = U := by
  have hPush := (List.mem_append.mp hU).resolve_left hNew
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hPush
  refine ⟨V, hV, fun h => hNew (passiveWorkingRequest_requirement_project r R W refines h), rfl⟩

/-- Refinement relations of pushed, working and join requests.
(1) A new request refines its working request over any old refinement of its push;
(2) pushing preserves refinement and growth extensions;
(3) a later extension of a working request yields a later extension of its old
request by the join request, the push of the extension refines the join, and the
extension refines (and later-extends from the old working request) the working
request over any old refinement of the join that later-extends the old request. -/
def PassiveRequestFacts {b : Space n} (r : Space q) : Prop :=
  (∀ (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b),
    (passivePushRequest r R).Refines W → R.Refines (passiveWorkingRequest r R W)) ∧
  (∀ (R R' : PacketRequest m (n + q) k (Fin.append b r)),
    R.Refines R' → (passivePushRequest r R).Refines (passivePushRequest r R')) ∧
  (∀ (L R : PacketRequest m (n + q) k (Fin.append b r)),
    L.GrowthExtension R → (passivePushRequest r L).GrowthExtension (passivePushRequest r R)) ∧
  (∀ (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
      (R' : PacketRequest m (n + q) k (Fin.append b r)) (ε : ℝ) (hε : 0 < ε),
    (passivePushRequest r R).Refines W →
    LaterRequestExtension (passiveWorkingRequest r R W) R' →
      LaterRequestExtension W (passiveJoinRequest r W R' ε hε) ∧
      (passivePushRequest r R').Refines (passiveJoinRequest r W R' ε hε) ∧
      ∀ W' : PacketRequest m n k b,
        LaterRequestExtension W W' → (passiveJoinRequest r W R' ε hε).Refines W' →
          R'.Refines (passiveWorkingRequest r R' W') ∧
          LaterRequestExtension (passiveWorkingRequest r R W) (passiveWorkingRequest r R' W'))

end Hilbert16.OrdinaryPacketPackages
