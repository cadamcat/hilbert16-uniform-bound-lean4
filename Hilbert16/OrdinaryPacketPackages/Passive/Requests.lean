import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryPacketPackages.Passive.MonotoneRooms
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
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

/-- Push a new request to the old germ, taking the ordinary projection of each
ordinary domain requirement. -/
def passivePushRequest {b : Space n} (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) : PacketRequest m n k b :=
  { requestWithWordsRoom R (passivePushWords R.derivatives)
    ((passiveWordFacts n q k).2.2.2.1 _ R.derivatives_sublist) (passivePushRoom r R.ordinary) with
    ordinaryDomainRequirements := R.ordinaryDomainRequirements.map ((passiveOrdinaryProjection (𝕜 := ℂ) n q) '' ·) }

end Hilbert16.OrdinaryPacketPackages
