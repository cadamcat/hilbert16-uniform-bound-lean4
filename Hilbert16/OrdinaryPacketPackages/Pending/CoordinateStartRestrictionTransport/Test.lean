import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem room_eq {sign : Bool} (B D : BandRoom sign)
    (hs : B.start = D.start) (hl : B.lower = D.lower)
    (hg : B.good = D.good) (ht : B.side = D.side) (hu : B.upper = D.upper)
    (hc : B.collarWidth = D.collarWidth) (hw : B.sideWidth = D.sideWidth) : B = D := by
  cases B
  cases D
  cases hs
  cases hl
  cases hg
  cases ht
  cases hu
  cases hc
  cases hw
  rfl

private theorem geometry_heq {P Q : FreePath F} (G : AngularGeometry P)
    (H : AngularGeometry Q) (hp : P = Q)
    (hr : G.room = H.room) (hs : G.commonStart = H.commonStart)
    (hd : HEq G.determination H.determination)
    (hw : G.sideWeight = H.sideWeight) (ht : G.sidePower = H.sidePower)
    (he : G.epsilon = H.epsilon) (hc : G.constant = H.constant)
    (hb : G.bufferPower = H.bufferPower) (herr : G.error = H.error)
    (hj : G.jetOrder = H.jetOrder) (hl : G.polylogPower = H.polylogPower)
    (hf : G.sideDefining = H.sideDefining) : HEq G H := by
  cases hp
  have hd' := eq_of_heq hd
  cases G
  cases H
  cases hr
  cases hs
  cases hd'
  cases hw
  cases ht
  cases he
  cases hc
  cases hb
  cases herr
  cases hj
  cases hl
  cases hf
  rfl

/-- A prescribed angular cut determines its packet test. -/
theorem restriction_unique {R : PacketRequest m n k b} {T U W : PacketTest F n b R}
    {s a : ℝ} (hU : PacketTestStartRestriction T U s a)
    (hW : PacketTestStartRestriction T W s a) : U = W := by
  have hp := hU.path.trans hW.path.symm
  have ho := hU.ordinary.trans hW.ordinary.symm
  have ha := hU.anchor.trans hW.anchor.symm
  have hr : U.geometry.room = W.geometry.room := by
    funext sign j
    apply room_eq
    · exact ((U.geometry.common_start sign j).trans hU.start).trans
        ((W.geometry.common_start sign j).trans hW.start).symm
    · exact (hU.rooms sign j).1.trans (hW.rooms sign j).1.symm
    · exact (hU.rooms sign j).2.1.trans (hW.rooms sign j).2.1.symm
    · exact (hU.rooms sign j).2.2.1.trans (hW.rooms sign j).2.2.1.symm
    · exact (hU.rooms sign j).2.2.2.1.trans (hW.rooms sign j).2.2.2.1.symm
    · exact (hU.rooms sign j).2.2.2.2.1.trans (hW.rooms sign j).2.2.2.2.1.symm
    · exact (hU.rooms sign j).2.2.2.2.2.trans (hW.rooms sign j).2.2.2.2.2.symm
  have hg : HEq U.geometry W.geometry := geometry_heq _ _ hp hr
    (hU.start.trans hW.start.symm) (hU.determination.trans hW.determination.symm)
    (hU.sideWeight.trans hW.sideWeight.symm) (hU.sidePower.trans hW.sidePower.symm)
    (hU.epsilon.trans hW.epsilon.symm) (hU.constant.trans hW.constant.symm)
    (hU.bufferPower.trans hW.bufferPower.symm) (hU.error.trans hW.error.symm)
    (hU.jetOrder.trans hW.jetOrder.symm) (hU.polylogPower.trans hW.polylogPower.symm)
    (hU.sideDefining.trans hW.sideDefining.symm)
  cases U
  cases W
  cases hp
  cases ho
  cases ha
  cases hg
  rfl

/-- Forgetting demands at the same backstep preserves a prescribed start restriction. -/
theorem restriction_weaken {R O : PacketRequest m n k b} {T U : PacketTest F n b O}
    {s a : ℝ} (h : PacketTestStartRestriction T U s a) (href : R.Refines O)
    (hB : R.backstep = O.backstep) :
    PacketTestStartRestriction (T.weaken href) (U.weaken href) s a where
  path := h.path
  ordinary := congrArg (fun t => t.weaken href.2.2.2.2.2.2.2.2.1) h.ordinary
  anchor := h.anchor
  input := h.input
  start := (U.weaken_commonStart_of_backstep href hB).trans h.start
  determination := h.determination
  sideDefining := h.sideDefining
  sideWeight := h.sideWeight
  sidePower := h.sidePower
  epsilon := h.epsilon
  constant := h.constant
  error := h.error
  jetOrder := h.jetOrder
  polylogPower := h.polylogPower
  bufferPower := h.bufferPower
  rooms := h.rooms
  domains := fun sign j => by
    rw [U.weaken_room_of_backstep href hB, T.weaken_room_of_backstep href hB]
    exact h.domains sign j
  collars := fun sign j => by
    rw [U.weaken_room_of_backstep href hB, T.weaken_room_of_backstep href hB]
    exact h.collars sign j
  fringes := fun sign j => by
    rw [U.weaken_room_of_backstep href hB, T.weaken_room_of_backstep href hB]
    exact h.fringes sign j

end Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport
