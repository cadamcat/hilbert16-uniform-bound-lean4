import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.CleanRoom.Calculus.FarPaths
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-!
# Depth-zero test laws of a field's core

Ordinary tests are paths with full forward domains beginning at a prescribed
backstep, in fixed angular rooms of one finite request, and a controlled family
has common bounds throughout each member's full forward domain
(`04-calculus.tex:40–56`). Narrowing a domain a finite number of times keeps the
same paths with starts farther out (`03-separation.tex:91–112`). At depth zero the
local determinations along controlled paths and their complex-point continuation
are hypotheses on the primitives (`04-calculus.tex:663–694`, "at depth zero they
are the primitive local-determination and controlled-path hypotheses").

Both are laws of a field's core along tests, not of the datum installed in the
field:

* `RootForwardFreeRoom C`: the free inputs of the core's free domain are reached far
  along the paths of controlled families (`Hilbert16.CleanRoom.FarPathFree`): for each
  finite request, after a refinement, every controlled family of every request refining
  it has one common far threshold past which, strictly after the prescribed backstep,
  the free input of every member lies in the free domain: the depth-zero law of a field
  at a root and of its uncut forward parents;
* `FamilyForwardRoom D A`: every member of the controlled family `A` keeps its
  free inputs in `D` along the forward part of its path, from some start on;
* `ForwardFreeRoom C`: for each finite request, a plan refining it and a controlled
  family of the plan's working request covering its comparisons, chosen with the
  core, with `FamilyForwardRoom` on the core's free domain: the forward room of a
  cut, chosen with the family it is read on;
* `ComplexDatumLaw C`: the core carries a packet datum with the room-conditional
  complex path supply whose certified families also allow the prescribed later
  starts and the rebases to smaller ordinary rooms (the laws under which the
  field re-prepared on that datum extends by passive inputs literally);
* `FieldTestLaws P`: both laws for the core of a field.

The free inputs of a test depend only on its free path: they are the free block
of its real source path (`packetRealSourcePath`).
Source: `03-separation.tex:78–112`; `04-calculus.tex:40–56,663–694`.
-/

noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The depth-zero forward law of a field at a root: the free domain of the core is reached
far along the paths of controlled families. For every finite request there is a refinement
such that every controlled family of every request refining it, whose members follow the free
rules of the flag, has one common far threshold in the rate and gap inequalities with the free
input of every member in the free domain at every time strictly past the prescribed backstep
at which the threshold holds; the threshold reads the common bounds of the family, and no
start is chosen for a path (`04-calculus.tex:46–55,66–72`; `07-regular.tex:598–603`). At depth
zero the controlled-path assertions are hypotheses on the primitives
(`04-calculus.tex:663–673`), along the independent free paths (`03-separation.tex:78–80`).
Source: `02-flags.tex:286–336`; `03-separation.tex:78–112`; `04-calculus.tex:40–77,663–673`. -/
def RootForwardFreeRoom (C : PacketCore Tag F n b) : Prop :=
  Hilbert16.CleanRoom.FarPathFree F b C.freeDomain

/-- The core carries a packet datum with the room-conditional complex path
supply, on which the certified families allow prescribed later starts and
rebases to smaller ordinary rooms, and whose availability states have label growth
at the forward production's growth constant (the start restrictions of a monomial or
polynomial of the field are taken through the states of these families). One datum
carries all four, so the field re-prepared on it has the passive-extension laws and
keeps the complex supply through passive inputs. Source: `03-separation.tex:91–112,
1211–1287`; `04-calculus.tex:46–77,288–354,663–794`. -/
def ComplexDatumLaw (C : PacketCore Tag F n b) : Prop :=
  ∃ D : PacketData C, Nonempty (RoomComplexPathSupply C D) ∧
    CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
    CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
    AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound

/-- The depth-zero test laws of a field's core.
Source: `03-separation.tex:78–112`; `04-calculus.tex:40–56,663–794`. -/
structure FieldTestLaws (P : RealPacketField Tag F n b) : Prop where
  forward : RootForwardFreeRoom P.core
  complex : ComplexDatumLaw P.core

/-- A forward free room is a property of the free domain alone.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,663–673`. -/
theorem RootForwardFreeRoom.of_freeDomain_eq {C C' : PacketCore Tag F n b}
    (h : C'.freeDomain = C.freeDomain) (hC : RootForwardFreeRoom C) : RootForwardFreeRoom C' := by
  change Hilbert16.CleanRoom.FarPathFree F b C'.freeDomain
  rw [h]
  exact hC

end Hilbert16.LocalElimination
