import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarPaths
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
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

set_option autoImplicit false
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

/-- Every member of one controlled family keeps its free inputs in `D` along the forward
part of its path, from some start on: a controlled family has its bounds throughout each
member's full forward domain (`04-calculus.tex:46–56`), and further fixed-budget estimates
hold eventually on the same path (`03-separation.tex:105–108`).
Source: `04-calculus.tex:46–56`; `03-separation.tex:105–108`. -/
def FamilyForwardRoom (D : Set (Space k)) {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) : Prop :=
  ∀ i, ∃ s : ℝ, ∀ u : ℝ, s < u →
    (fun j : Fin k => (Complex.exp ((A.test i).path.freeLog u j)).re) ∈ D

/-- The forward room of a cut: for every finite request, a plan whose working request
refines it and a controlled family of that working request covering the plan's
comparisons, chosen with the core, whose members keep their free inputs in the core's free
domain from some start on. The room of an elimination is chosen after the finite formulas
(`05-elimination.tex:120–127,156–162,466–490`), as a room of far real inputs of the
family it is read on (`04-calculus.tex:675–687`); the family has its bounds on each
member's full forward domain (`04-calculus.tex:46–56`).
Source: `04-calculus.tex:46–56,675–687`; `05-elimination.tex:120–127,156–162,466–490`;
`03-separation.tex:105–108`. -/
def ForwardFreeRoom (C : PacketCore Tag F n b) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ (P : QuantitativePacketPlan R)
    (A : ControlledPacketTests F b P.working ℕ),
    A.Covers P.comparisons ∧ FamilyForwardRoom C.freeDomain A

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

/-- The forward room of a cut is a property of the free domain alone.
Source: `04-calculus.tex:46–56`. -/
theorem ForwardFreeRoom.of_freeDomain_le {Tag' : Type} {C : PacketCore Tag F n b}
    {C' : PacketCore Tag' F n b} (h : C.freeDomain ⊆ C'.freeDomain) (hC : ForwardFreeRoom C) :
    ForwardFreeRoom C' := by
  intro R
  obtain ⟨P, A, cover, room⟩ := hC R
  exact ⟨P, A, cover, fun i => by
    obtain ⟨s, hs⟩ := room i
    exact ⟨s, fun u hu => h (hs u hu)⟩⟩

/-- The forward room of a cut is a property of the free domain alone.
Source: `04-calculus.tex:46–56`. -/
theorem ForwardFreeRoom.of_freeDomain_eq {Tag' : Type} {C : PacketCore Tag F n b}
    {C' : PacketCore Tag' F n b} (h : C'.freeDomain = C.freeDomain) (hC : ForwardFreeRoom C) :
    ForwardFreeRoom C' :=
  hC.of_freeDomain_le h.symm.le

/-- The depth-zero law gives the forward room of the datum's own controlled families: the
targets of the original anchor production (`PacketData.uniform_forward_anchors`), the
independent anchor tests through them (`PacketAvailability.through_anchors`), covering the
planned comparisons; their working request refines the refinement of the depth-zero law, so
each member enters the free domain once the common far threshold of the family holds
(`03-separation.tex:91–112`; `04-calculus.tex:46–77,663–673`).
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,663–673`. -/
theorem RootForwardFreeRoom.forward {C : PacketCore Tag F n b} (D : PacketData C)
    (root : RootForwardFreeRoom C) : ForwardFreeRoom C := by
  intro R
  obtain ⟨Q, refines, tail⟩ := Hilbert16.CleanRoom.FarPathFree.eventually root R
  obtain ⟨targets⟩ := D.uniform_forward_anchors.targets Q
  obtain ⟨I, _, _⟩ := D.availability.through_anchors Q targets
  exact ⟨{ working := (D.plan Q).working
           refines := refines.trans (D.plan Q).refines
           comparisons := (D.plan Q).comparisons
           comparisons_clockFree := (D.plan Q).comparisons_clockFree }, I.family,
    I.comparisons, tail I.family (D.plan Q).refines⟩

/-- A choice, for every finite request, of a plan whose working request refines it and a
controlled family of that working request covering the plan's comparisons: the family an
elimination reads once its finite formulas are fixed (`04-calculus.tex:34–56`), chosen with
the room of far real inputs (`03-separation.tex:91–112`).
Source: `04-calculus.tex:34–56`; `03-separation.tex:91–112`. -/
structure ForwardFamilyChoice (F : FlagSignature m k) (b : Space n) where
  /-- The plan of each finite request. Source: `04-calculus.tex:34–39`. -/
  plan : ∀ R : PacketRequest m n k b, QuantitativePacketPlan R
  /-- The controlled family of its working request. Source: `04-calculus.tex:46–56`. -/
  family : ∀ R : PacketRequest m n k b, ControlledPacketTests F b (plan R).working ℕ
  /-- The family covers the planned comparisons. Source: `03-separation.tex:91–105`. -/
  covers : ∀ R : PacketRequest m n k b, (family R).Covers (plan R).comparisons

/-- The forward room of a core read on the families of one choice: every member of the
chosen family of every finite request keeps its free inputs in the core's free domain from
some start on. Rooms read on the same choice intersect, as the estimates of one controlled
family hold together on its members (`04-calculus.tex:46–77`).
Source: `04-calculus.tex:46–77`; `03-separation.tex:105–108`. -/
def ForwardFreeRoomOf (χ : ForwardFamilyChoice F b) (C : PacketCore Tag F n b) : Prop :=
  ∀ R : PacketRequest m n k b, FamilyForwardRoom C.freeDomain (χ.family R)

/-- A room read on a choice is a forward room of the core.
Source: `04-calculus.tex:46–56`. -/
theorem ForwardFreeRoomOf.forward {χ : ForwardFamilyChoice F b} {C : PacketCore Tag F n b}
    (h : ForwardFreeRoomOf χ C) : ForwardFreeRoom C :=
  fun R => ⟨χ.plan R, χ.family R, χ.covers R, h R⟩

/-- A room read on a choice is a property of the free domain alone.
Source: `04-calculus.tex:46–56`. -/
theorem ForwardFreeRoomOf.mono {Tag' : Type} {χ : ForwardFamilyChoice F b}
    {C : PacketCore Tag F n b} {C' : PacketCore Tag' F n b}
    (sub : C.freeDomain ⊆ C'.freeDomain) (h : ForwardFreeRoomOf χ C) : ForwardFreeRoomOf χ C' :=
  fun R i => by
    obtain ⟨s, hs⟩ := h R i
    exact ⟨s, fun u hu => sub (hs u hu)⟩

/-- Two rooms read on one choice give the room of any core containing their intersection:
each member enters both from the later of its two starts.
Source: `04-calculus.tex:46–77`. -/
theorem ForwardFreeRoomOf.inter {Tag₁ Tag₂ Tag' : Type} {χ : ForwardFamilyChoice F b}
    {C₁ : PacketCore Tag₁ F n b} {C₂ : PacketCore Tag₂ F n b} {C : PacketCore Tag' F n b}
    (h₁ : ForwardFreeRoomOf χ C₁) (h₂ : ForwardFreeRoomOf χ C₂)
    (sub : C₁.freeDomain ∩ C₂.freeDomain ⊆ C.freeDomain) : ForwardFreeRoomOf χ C :=
  fun R i => by
    obtain ⟨s, hs⟩ := h₁ R i
    obtain ⟨t, ht⟩ := h₂ R i
    exact ⟨max s t, fun u hu =>
      sub ⟨hs u ((le_max_left _ _).trans_lt hu), ht u ((le_max_right _ _).trans_lt hu)⟩⟩

/-- The families of the depth-zero producer as a choice: for every request, the plan of
the datum at the refinement the depth-zero law gives, and the independent anchor tests
through the targets of the original anchor production.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,663–673`. -/
noncomputable def RootForwardFreeRoom.choice {C : PacketCore Tag F n b} (D : PacketData C)
    (root : RootForwardFreeRoom C) : ForwardFamilyChoice F b where
  plan R :=
    { working := (D.plan (root R).choose).working
      refines := (root R).choose_spec.1.trans (D.plan (root R).choose).refines
      comparisons := (D.plan (root R).choose).comparisons
      comparisons_clockFree := (D.plan (root R).choose).comparisons_clockFree }
  family R := (D.availability.through_anchors (root R).choose
    (Classical.choice (D.uniform_forward_anchors.targets (root R).choose))).choose.family
  covers R := (D.availability.through_anchors (root R).choose
    (Classical.choice (D.uniform_forward_anchors.targets (root R).choose))).choose.comparisons

/-- The depth-zero law gives the room read on its own choice.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,663–673`. -/
theorem RootForwardFreeRoom.forwardOf {C : PacketCore Tag F n b} (D : PacketData C)
    (root : RootForwardFreeRoom C) : ForwardFreeRoomOf (root.choice D) C := fun R i =>
  Hilbert16.CleanRoom.farPath_family_eventually (root R).choose_spec.2 ((root.choice D).family R)
    (D.plan (root R).choose).refines i

#print axioms ForwardFreeRoomOf.inter
#print axioms RootForwardFreeRoom.forwardOf
#print axioms RootForwardFreeRoom
#print axioms FamilyForwardRoom
#print axioms ForwardFreeRoom
#print axioms ForwardFreeRoom.of_freeDomain_le
#print axioms ForwardFreeRoom.of_freeDomain_eq
#print axioms RootForwardFreeRoom.forward
#print axioms ComplexDatumLaw
#print axioms FieldTestLaws
#print axioms RootForwardFreeRoom.of_freeDomain_eq

end Hilbert16.LocalElimination
