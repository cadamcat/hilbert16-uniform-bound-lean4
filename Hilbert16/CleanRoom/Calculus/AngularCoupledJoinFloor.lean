import Hilbert16.CleanRoom.Calculus.AngularCoupledSourceFloors
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
/-! # The seam floor of a coupled packet with cutoff piece sources

The original terms in the coupled pieces keep their cutoff mechanisms.
The new seam terms carry the join floor supplied by the successive
truncations. Source: `03-separation.tex:174–205,1065–1116`.
-/

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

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

end Hilbert16.CleanRoom
