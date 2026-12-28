import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The cut balls about transported points

At every prefix use the final clock both for the center of the ball
and for the width. Freezing the original inputs at this center leaves
the linear part of the projection unchanged.
Source: `05-elimination.tex:96–98,413–435,495–506,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z : Endpoint source}
  (C : Segment X I E)

def hitSlice (Z : Endpoint source) (tail : Z.Earlier E) (a : ℕ) : Set (Space (Z.n + Z.k)) :=
  {x | C.freezeAt Z (C.hitAt Z tail a) x = x}

def HitRoom (Z : Endpoint source) (tail : Z.Earlier E) (ρ : ℕ → ℝ) (power : ℕ) : Prop :=
  RoomIn (C.hitAt Z tail) (C.hitScale ρ) power (C.hitSlice Z tail) Z.field.core.realDomain

theorem hitSlice_eq (tail : Z.Earlier E) (kZ : I.k = Z.k) (a : ℕ) :
    C.hitSlice Z tail a = frozenSlice (fun j => Fin.cast kZ (C.retention.free j))
      (C.hitAt Z tail) a := by
  ext x
  simp only [hitSlice, frozenSlice, Set.mem_setOf_eq]
  constructor
  · intro hx j
    have e := congrFun hx (Fin.natAdd Z.n (Fin.cast kZ (C.retention.free j)))
    simp only [freezeAt] at e
    split_ifs at e with h
    · exact e.symm
    · exact absurd ⟨j, rfl⟩ h
  · intro hx
    funext i
    simp only [freezeAt]
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have hi : i = Fin.natAdd Z.n (Fin.cast kZ (C.retention.free j)) := Fin.ext hj
      subst hi
      exact (hx j).symm
    · rfl

theorem freezeAt_affine (Z : Endpoint source) (q x : Space (Z.n + Z.k)) :
    C.freezeAt Z q x = C.freezeAt Z q 0 + C.freezeLinear Z x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = Z.n + (C.retention.free j).val
  · simp [freezeAt, freezeLinear, fixed]
  · simp [freezeAt, freezeLinear, fixed]

#print axioms hitSlice_eq
#print axioms freezeAt_affine

end Hilbert16.CleanRoom.Segment
