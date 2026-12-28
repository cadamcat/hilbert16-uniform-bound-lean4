import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Selecting members of a simultaneous complex interpolation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C} {R Q : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b (data.plan Q).working ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {atoms : List (PacketAtom C)}
  {points : ι → ℂ} {K : ComplexPathLiftControl}

/-- Selecting samples from an already constructed interpolation keeps its
actual paths, numerical control, atom germs and selected histories.
Source: 03-separation.tex:91–112,1211–1218;
04-calculus.tex:46–77,223–241,695–794. -/
def _root_.Hilbert16.Blueprint.ComplexPacketLiftFamily.reindex
    (L : ComplexPacketLiftFamily (D := data) (R := Q) A E atoms points K)
    (index : κ → ι) :
    ComplexPacketLiftFamily (D := data) (R := Q) (A.reindex index)
      (fun i => E (index i)) atoms (points ∘ index) K where
  request := L.request
  family := L.family.reindex index
  evaluation := fun i => L.evaluation (index i)
  covers := L.covers
  order := L.order
  supply := L.supply
  history := L.history ∘ index
  history_request := fun i => L.history_request (index i)
  history_test := fun i => L.history_test (index i)
  history_lifts := fun i => L.history_lifts (index i)
  freeLog := fun i => L.freeLog (index i)
  jets := fun i => L.jets (index i)
  input := fun i => L.input (index i)
  anchor := fun i => L.anchor (index i)
  ready := fun i => L.ready (index i)
  common_bound := L.common_bound
  small_jets := L.small_jets
  geometry_error := L.geometry_error
  polylog_bound := fun i => L.polylog_bound (index i)
  buffer_bound := fun i => L.buffer_bound (index i)
  domains := fun i => L.domains (index i)
  germs := fun i => L.germs (index i)

theorem LiftedPrefix.reindex {L : ComplexPacketLiftFamily (D := data) (R := Q) A E atoms points K}
    (held : LiftedPrefix L) (index : κ → ι) : LiftedPrefix (L.reindex index) :=
  ⟨held.growth, fun i => held.bands (index i)⟩

/-- A subfamily keeps the actual common angular parameters. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.InAngularRooms.reindex
    {B : ControlledPacketTests F b R ι} (angular : B.InAngularRooms) (index : κ → ι) :
    (B.reindex index).InAngularRooms :=
  angular.elim fun p h => ⟨p, h.1, fun i => h.2 (index i)⟩

#print axioms ComplexPacketLiftFamily.reindex
#print axioms LiftedPrefix.reindex
#print axioms ControlledPacketTests.InAngularRooms.reindex

end Hilbert16.InversePackets.DatumEstimates
