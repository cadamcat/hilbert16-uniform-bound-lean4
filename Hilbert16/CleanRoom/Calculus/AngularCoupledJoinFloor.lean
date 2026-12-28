import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularCoupledSourceFloors
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularRetainedPieceSources
/-! # The seam floor of a coupled packet with cutoff piece sources

The original terms in the coupled pieces keep their cutoff mechanisms.
The new seam terms carry the join floor supplied by the successive
truncations. Source: `03-separation.tex:174–205,1065–1116`.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The inherited terms require no positive atom charge if their physical
mechanisms are cutoffs. Only the new seam entries pay the prescribed
measured floor. -/
theorem joinSourceFloor_of_cutoff_piece_origins (B : DifferentiatedPacketBounds A E)
    {r : ℝ} (origins : ∀ i sign q,
      let j := (G.packet i sign).sourceBand q
      PieceSourceOrigin B i sign j ⟨j.castSucc, prefixCoefficients ell j⟩
        ((G.packet i sign).source q) ∨
      r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower)
    (cutoffs : ∀ q : PacketSourceIndex B.toUniformPacketBounds, q.term.mechanism.joinIndex = none) :
    JoinSourceFloor G r := by
  intro i sign q z active j join
  exact measured_coupledSource_floor_of_origins B origins
    (fun _ _ _ {_} mechanism => mechanism.joinIndex = some j)
    (fun _ _ _ _ idx _ _ _ _ _ _ _ selected => by
      rw [cutoffs idx] at selected
      cases selected) i sign q z active join

/-- The measured floor at the current seam is local to that seam.
The original piece terms have no selected join mechanism. -/
theorem precedingJoinSourceFloor_of_cutoff_piece_origins (B : DifferentiatedPacketBounds A E)
    {r : ℝ} (origins : ∀ i sign q,
      let j := (G.packet i sign).sourceBand q
      PieceSourceOrigin B i sign j ⟨j.castSucc, prefixCoefficients ell j⟩
        ((G.packet i sign).source q) ∨ ∀ (hp : 0 < p.val),
        ((G.packet i sign).source q).mechanism.joinIndex = some (previousLevel p hp) →
          r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower)
    (cutoffs : ∀ q : PacketSourceIndex B.toUniformPacketBounds, q.term.mechanism.joinIndex = none) :
    PrecedingJoinSourceFloor G r := by
  intro i sign hp q z active index
  rcases origins i sign q with original | seam
  · have floor := original.measured_floor_of_read (r := 2 * r) active
      (fun {_} mechanism => mechanism.joinIndex = some (previousLevel p hp)) index
      (fun a _ _ _ _ _ _ _ selected => by
        rw [cutoffs a] at selected
        cases selected)
    linarith only [floor]
  · exact seam hp index

#print axioms precedingJoinSourceFloor_of_cutoff_piece_origins

#print axioms joinSourceFloor_of_cutoff_piece_origins

end Hilbert16.CleanRoom
