import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.AnchorToHit
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalOpening
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalComparison
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TubeComparison
/-! # Comparisons of all paired positions through the correction

Read the independent input estimates and the equation and graph
estimates from the actual earlier positions. The suffix correction
transports all three and leaves the structural matching unchanged.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573`. -/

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
  {B' : PacketRegimeWitness E.field.core} {H' : StageHistory source E.slots B'}
  {S : Segment E E H'.endpoint}

def pairedComparisons (R : LiftRequest X I L) (V : Segment X I E) (O : Endpoint source)
    (ρ : ℕ → ℝ) (pw order accuracy : ℕ) : Prop :=
  ∀ i < C.changes.length, ∀ c, C.changes[i]? = some c → c.shape.isSome →
    ∃ j < V.changes.length,
      V.structuralIndex j + C.shape.length = C.structuralIndex i + V.shape.length ∧
      (∃ h, V.changes[j]? = some h ∧ h.shape.isSome) ∧
      O.Earlier (V.stage j) ∧ O.Earlier (V.stage (j + 1)) ∧
      R.inputsAtAnchor V (C.stage i) (V.stage j) ρ pw order accuracy ∧
      R.inputsAtAnchor V (C.stage (i + 1)) (V.stage (j + 1)) ρ pw order accuracy ∧
      ∀ (l q d : ℕ) (b : Space l) (v : Space q) (idx : Fin q → Fin (d + 1)),
        D.instructions[C.boundary (i + 1) - 1]? = some (.solve b v idx) →
        ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin q → Fin (d' + 1)),
          E.instructions[V.boundary (j + 1) - 1]? = some (.solve b' v idx') ∧
          O.Earlier (E.atStep (V.boundary (j + 1) - 1)) ∧
          R.trialAtAnchor V (D.atStep (C.boundary (i + 1) - 1))
            (E.atStep (V.boundary (j + 1) - 1)) ρ pw order accuracy l l' idx idx' ∧
          R.tubeAtAnchor V (D.atStep (C.boundary (i + 1) - 1)) (C.stage (i + 1))
            (E.atStep (V.boundary (j + 1) - 1)) (V.stage (j + 1)) ρ pw pw order accuracy l l' idx idx'

set_option maxHeartbeats 1500000 in
theorem pairedComparisons.select (paired : R.pairedComparisons V O ρ pw order accuracy)
    (chron : R.Chronological V) (last : R.inputsAtAnchor V D E ρ pw order accuracy)
    (init : I.Earlier O) (hk : I.k = O.k) (start : O.Earlier E)
    (steps : S.changes = [.select, .adjust]) (inp : E.inputAt H'.endpoint S.earlier = id)
    (stable : O.StableThrough H'.endpoint (fun j => Fin.cast hk (V.retention.free j))
      ((V.extend S).hitScale ρ) pw) :
    R.Comparisons (V.extend S) ρ (fun _ => pw) (fun _ => pw) order accuracy ∧
    R.Tubes (V.extend S) ρ (fun _ => pw) (fun _ => pw) order accuracy := by
  let V' := V.extend S
  refine ⟨⟨chron.select steps, last.last init hk start inp stable, ?_⟩, ?_⟩
  · intro i hi c hc active
    obtain ⟨j, hj, offset, change, h₁, h₂, pre, post, equations⟩ := paired i hi c hc active
    obtain ⟨lt, count, before, after, letter⟩ := Segment.selected_position hj S
    refine ⟨j, lt, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [count, Segment.selected_shape (S := S) V steps]
    · rwa [letter]
    · rw [before]
      have h : R.inputsAtAnchor V' (C.stage i) (V.stage j) ρ pw order accuracy := pre
      exact h.to_hit init hk stable h₁ ((V.stage_earlier j).trans S.earlier)
    · rw [after]
      have h : R.inputsAtAnchor V' (C.stage (i + 1)) (V.stage (j + 1)) ρ pw order accuracy := post
      exact h.to_hit init hk stable h₂ ((V.stage_earlier _).trans S.earlier)
    · intro l q d b v idx atOld
      obtain ⟨l', d', b', idx', atNew, h, trial, _⟩ := equations l q d b v idx atOld
      obtain ⟨mem, eq⟩ := Segment.selected_instruction S hj atNew
      refine ⟨l', d', b', idx', mem, ?_⟩
      rw [eq]
      have t : R.trialAtAnchor V' _ _ ρ pw order accuracy l l' idx idx' := trial
      exact t.to_hit init hk stable h ((E.atStep_earlier _).trans S.earlier)
  · intro i hi c hc active l q d b v idx atOld
    obtain ⟨j, hj, offset, change, _, _, _, _, equations⟩ := paired i hi c hc active
    obtain ⟨l', d', b', idx', atNew, h, _, tube⟩ := equations l q d b v idx atOld
    obtain ⟨lt, count, _, after, letter⟩ := Segment.selected_position hj S
    obtain ⟨mem, eq⟩ := Segment.selected_instruction S hj atNew
    refine ⟨j, lt, ?_, ?_, l', d', b', idx', mem, ?_⟩
    · rwa [count, Segment.selected_shape (S := S) V steps]
    · rwa [letter]
    · rw [eq, after]
      have t : R.tubeAtAnchor V' _ _ _ _ ρ pw pw order accuracy l l' idx idx' := tube
      exact t.to_hit hk stable h ((V.stage_earlier _).trans S.earlier)

#print axioms pairedComparisons.select

end Hilbert16.CleanRoom.LiftRequest
