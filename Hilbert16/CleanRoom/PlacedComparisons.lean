import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.AnchorToHit
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PairedComparisons
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TubeComparison
/-! # The common comparisons without a final adjustment

If the ratio is not calibrated, keep the lifted independent anchors
as they are. At earlier positions the comparisons are still made at
the points transported from these final anchors.
Source: `05-elimination.tex:233–252,319–332,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ}

theorem pairedComparisons.at_endpoint (paired : R.pairedComparisons V O ρ pw order accuracy)
    (chron : R.Chronological V) (last : R.inputsAtAnchor V D E ρ pw order accuracy)
    (init : I.Earlier O) (hk : I.k = O.k) (start : O.Earlier E)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free j)) (V.hitScale ρ) pw) :
    R.Comparisons V ρ (fun _ => pw) (fun _ => pw) order accuracy ∧
    R.Tubes V ρ (fun _ => pw) (fun _ => pw) order accuracy := by
  refine ⟨⟨chron, last.to_hit init hk stable start (Or.inl rfl), ?_⟩, ?_⟩
  · intro i hi c hc active
    obtain ⟨j, hj, offset, change, h₁, h₂, pre, post, equations⟩ := paired i hi c hc active
    refine ⟨j, hj, offset, change, pre.to_hit init hk stable h₁ (V.stage_earlier _),
      post.to_hit init hk stable h₂ (V.stage_earlier _), ?_⟩
    intro l q d b v idx atOld
    obtain ⟨l', d', b', idx', atNew, h, trial, _⟩ := equations l q d b v idx atOld
    exact ⟨l', d', b', idx', atNew, trial.to_hit init hk stable h (E.atStep_earlier _)⟩
  · intro i hi c hc active l q d b v idx atOld
    obtain ⟨j, hj, offset, change, _, _, _, _, equations⟩ := paired i hi c hc active
    obtain ⟨l', d', b', idx', atNew, h, _, tube⟩ := equations l q d b v idx atOld
    exact ⟨j, hj, offset, change, l', d', b', idx', atNew, tube.to_hit hk stable h (V.stage_earlier _)⟩

#print axioms pairedComparisons.at_endpoint

end Hilbert16.CleanRoom.LiftRequest
