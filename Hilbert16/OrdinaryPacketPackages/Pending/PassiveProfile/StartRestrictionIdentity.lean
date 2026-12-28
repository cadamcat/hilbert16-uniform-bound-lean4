import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveInitialTailState
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Filter
open scoped Topology
open private bandRoom_of_data angularGeometry_of_data from
  Hilbert16.OrdinaryPacketPackages.Pending.PassiveInitialTailState

/- Compare both restrictions to their common old test. The path, ordinary
test, anchor, room contour data and geometry data agree. Use the existing
private bandRoom_of_data and angularGeometry_of_data through OpenPrivate,
then compare PacketTest data as in packetTest_fixed_start. Determination
identities compose as HEq after the path equalities are transported. -/
/-- Two restrictions of the same packet test at the same start and anchor
have exactly the same retained test data.
Source: 03-separation.tex:106–112; 04-calculus.tex:46–77. -/
theorem passiveProfile_startRestriction_eq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T U V : PacketTest F n b R) (s a : ℝ)
    (left : PacketTestStartRestriction T U s a)
    (right : PacketTestStartRestriction T V s a) : U = V := by
  have hpath : U.path = V.path := left.path.trans right.path.symm
  have hord : U.ordinary = V.ordinary := left.ordinary.trans right.ordinary.symm
  have hanchor : U.workingAnchor = V.workingAnchor := left.anchor.trans right.anchor.symm
  have hstart : U.geometry.commonStart = V.geometry.commonStart :=
    left.start.trans right.start.symm
  have hsideW : U.geometry.sideWeight = V.geometry.sideWeight :=
    left.sideWeight.trans right.sideWeight.symm
  have hsideP : U.geometry.sidePower = V.geometry.sidePower :=
    left.sidePower.trans right.sidePower.symm
  have heps : U.geometry.epsilon = V.geometry.epsilon :=
    left.epsilon.trans right.epsilon.symm
  have hconst : U.geometry.constant = V.geometry.constant :=
    left.constant.trans right.constant.symm
  have herr : U.geometry.error = V.geometry.error := left.error.trans right.error.symm
  have hjet : U.geometry.jetOrder = V.geometry.jetOrder :=
    left.jetOrder.trans right.jetOrder.symm
  have hpoly : U.geometry.polylogPower = V.geometry.polylogPower :=
    left.polylogPower.trans right.polylogPower.symm
  have hbuf : U.geometry.bufferPower = V.geometry.bufferPower :=
    left.bufferPower.trans right.bufferPower.symm
  have hsideD : U.geometry.sideDefining = V.geometry.sideDefining :=
    left.sideDefining.trans right.sideDefining.symm
  have hroom : U.geometry.room = V.geometry.room := by
    funext sign j
    apply bandRoom_of_data
    · calc (U.geometry.room sign j).start = U.geometry.commonStart :=
          U.geometry.common_start sign j
      _ = s := left.start
      _ = V.geometry.commonStart := right.start.symm
      _ = (V.geometry.room sign j).start := (V.geometry.common_start sign j).symm
    · exact (left.rooms sign j).1.trans (right.rooms sign j).1.symm
    · exact (left.rooms sign j).2.1.trans (right.rooms sign j).2.1.symm
    · exact (left.rooms sign j).2.2.1.trans (right.rooms sign j).2.2.1.symm
    · exact (left.rooms sign j).2.2.2.1.trans (right.rooms sign j).2.2.2.1.symm
    · exact (left.rooms sign j).2.2.2.2.1.trans (right.rooms sign j).2.2.2.2.1.symm
    · exact (left.rooms sign j).2.2.2.2.2.trans (right.rooms sign j).2.2.2.2.2.symm
  cases U with
  | mk path ordinary workingAnchor _ geometry _ _ _ _ _ _ _ =>
    cases V with
    | mk path' ordinary' workingAnchor' _ geometry' _ _ _ _ _ _ _ =>
      cases hpath
      cases hord
      cases hanchor
      have hgeom : geometry = geometry' :=
        angularGeometry_of_data hroom hstart
          (eq_of_heq (left.determination.trans right.determination.symm))
          hsideW hsideP heps hconst herr hjet hpoly hbuf hsideD
      cases hgeom
      rfl

end Hilbert16.OrdinaryPacketPackages
