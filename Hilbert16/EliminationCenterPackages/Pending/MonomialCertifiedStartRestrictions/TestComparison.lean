import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialAvailability
/-! # Uniqueness of prescribed angular restrictions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.EliminationCenterPackages.MonomialStart

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem room_ext {sign : Bool} (U V : BandRoom sign)
    (hs : U.start = V.start) (hl : U.lower = V.lower)
    (hg : U.good = V.good) (hside : U.side = V.side)
    (hu : U.upper = V.upper) (hc : U.collarWidth = V.collarWidth)
    (hw : U.sideWidth = V.sideWidth) : U = V := by
  cases U
  cases V
  congr 1

private theorem geometry_ext {P Q : FreePath F} (U : AngularGeometry P)
    (V : AngularGeometry Q) (hp : P = Q)
    (hr : U.room = V.room) (hs : U.commonStart = V.commonStart)
    (hd : HEq U.determination V.determination)
    (hsw : U.sideWeight = V.sideWeight) (hsp : U.sidePower = V.sidePower)
    (he : U.epsilon = V.epsilon) (hc : U.constant = V.constant)
    (hb : U.bufferPower = V.bufferPower) (herr : U.error = V.error)
    (hj : U.jetOrder = V.jetOrder) (hpoly : U.polylogPower = V.polylogPower)
    (hsd : U.sideDefining = V.sideDefining) : HEq U V := by
  cases hp
  have hdet := eq_of_heq hd
  apply heq_of_eq
  cases U
  cases V
  congr 1

/-- Two restrictions at the same prescribed start and anchor retain identical
geometric data, including the full rooms and determinations.
Source: 03-separation.tex:106–112; 04-calculus.tex:46–77. -/
theorem restriction_unique {R : PacketRequest m n k b} {T U V : PacketTest F n b R}
    {s a : ℝ} (hU : PacketTestStartRestriction T U s a)
    (hV : PacketTestStartRestriction T V s a) : U = V := by
  have hp : U.path = V.path := hU.path.trans hV.path.symm
  have ho : U.ordinary = V.ordinary := hU.ordinary.trans hV.ordinary.symm
  have ha : U.workingAnchor = V.workingAnchor := hU.anchor.trans hV.anchor.symm
  have hr : U.geometry.room = V.geometry.room := by
    funext sign j
    exact room_ext _ _
      (((U.geometry.common_start sign j).trans hU.start).trans
        ((V.geometry.common_start sign j).trans hV.start).symm)
      ((hU.rooms sign j).1.trans (hV.rooms sign j).1.symm)
      ((hU.rooms sign j).2.1.trans (hV.rooms sign j).2.1.symm)
      ((hU.rooms sign j).2.2.1.trans (hV.rooms sign j).2.2.1.symm)
      ((hU.rooms sign j).2.2.2.1.trans (hV.rooms sign j).2.2.2.1.symm)
      ((hU.rooms sign j).2.2.2.2.1.trans (hV.rooms sign j).2.2.2.2.1.symm)
      ((hU.rooms sign j).2.2.2.2.2.trans (hV.rooms sign j).2.2.2.2.2.symm)
  have hg : HEq U.geometry V.geometry := geometry_ext _ _ hp hr
    (hU.start.trans hV.start.symm) (hU.determination.trans hV.determination.symm)
    (hU.sideWeight.trans hV.sideWeight.symm) (hU.sidePower.trans hV.sidePower.symm)
    (hU.epsilon.trans hV.epsilon.symm) (hU.constant.trans hV.constant.symm)
    (hU.bufferPower.trans hV.bufferPower.symm) (hU.error.trans hV.error.symm)
    (hU.jetOrder.trans hV.jetOrder.symm) (hU.polylogPower.trans hV.polylogPower.symm)
    (hU.sideDefining.trans hV.sideDefining.symm)
  cases U
  cases V
  cases hp
  cases ho
  cases ha
  cases eq_of_heq hg
  rfl

/-- Forgetting request demands commutes with a prescribed angular restriction.
Source: 03-separation.tex:108–112; 04-calculus.tex:34–77. -/
theorem restriction_weaken {R O : PacketRequest m n k b} (href : R.Refines O)
    (hback : R.backstep = O.backstep) {T U : PacketTest F n b O} {s a : ℝ}
    (h : PacketTestStartRestriction T U s a) :
    PacketTestStartRestriction (T.weaken href) (U.weaken href) s a where
  path := h.path
  ordinary := by
    dsimp only [PacketTest.weaken]
    rw [h.ordinary]
  anchor := h.anchor
  input := by
    funext z
    change Fin.append (U.ordinary.value z) (fun j => Complex.exp (U.path.freeLog z j)) = _
    rw [h.ordinary, h.path]
    rfl
  start := (U.weaken_commonStart_of_backstep href hback).trans h.start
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
    rw [U.weaken_room_of_backstep href hback, T.weaken_room_of_backstep href hback]
    exact h.domains sign j
  collars := fun sign j => by
    rw [U.weaken_room_of_backstep href hback, T.weaken_room_of_backstep href hback]
    exact h.collars sign j
  fringes := fun sign j => by
    rw [U.weaken_room_of_backstep href hback, T.weaken_room_of_backstep href hback]
    exact h.fringes sign j

end Hilbert16.EliminationCenterPackages.MonomialStart
